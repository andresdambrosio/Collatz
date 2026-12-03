"""Dirección 1 (2026-12-02, Ideas/rigidez_ciclos.md): ¿la presión de tamaño vuelve rígida la palabra de un ciclo?

Ciclo de Syracuse con k pasos impares y exponentes a_0..a_{k-1} >= 1, A = Σ a_i, D = 2^A - 3^k > 0.
El elemento que arranca en la posición j es x_j = S_j / D con
    S_j = Σ_{i<k} 3^{k-1-i} 2^{a_j + ... + a_{j+i-1}}   (índices mod k),
y x_min(a) = min_j x_j (racional; acá NO pedimos que sea entero). Fernández–Ibáñez (arXiv:2607.24844,
Teorema 7.3) prueban que el máximo de min_j S_j sobre las palabras con (k, A) fijos se alcanza, y sólo ahí
(salvo rotación), en la palabra de Christoffel. La pregunta es si ser *casi* máximo obliga a ser *casi*
Christoffel.

Fórmula de trabajo (exacta): con G_m = (a_0 + ... + a_{m-1}) - m·log2(3) (camino de la palabra respecto de la
pendiente log2 3, extendido periódicamente: G_{m+k} = G_m + ε, ε = A - k·log2 3),
    x_j = (3^k / (3 D)) · Σ_{i<k} 2^{G_{j+i} - G_j}.
O sea: x_j es grande si el camino, visto desde j, no baja mucho por debajo de G_j en una vuelta. x_min lo dan
los puntos más altos del camino, y vale ~ (1/(3Λ))·Σ_i 2^{-(profundidad de i bajo la cima)}, Λ = ln(2^A/3^k).

Medidas de distancia a la palabra de Christoffel:
  * δ(a) = max G - min G sobre una vuelta (discrepancia; la de Christoffel es < 1),
  * ham(a) = mínimo sobre rotaciones del número de posiciones en que a difiere de la composición de Christoffel.

Modos:
  python3 scripts/cycle_word_rigidity.py exhaust   # todas las composiciones, k <= 18 (hasta 2,1·10^7 palabras)
  python3 scripts/cycle_word_rigidity.py construct # familia explícita: Christoffel + una excursión (k grande)
  python3 scripts/cycle_word_rigidity.py mcmc      # muestreo uniforme del conjunto {x_min >= θ·max}, k = 41..665
  python3 scripts/cycle_word_rigidity.py random    # cuantiles de x_min/max para palabras uniformes al azar
  python3 scripts/cycle_word_rigidity.py real      # θ = 2^71 / max para k cerca de 7·10^10 y más allá
  python3 scripts/cycle_word_rigidity.py check     # recálculo exacto (Fraction) de los números reportados

Todo cabe en < 1 GB y cada modo tarda pocos minutos.
"""
import sys, math, itertools, random
from fractions import Fraction
import numpy as np

L23 = math.log2(3)
THETAS = [0.9, 0.5, 0.1, 0.01, 1e-3]


# ---------------------------------------------------------------- exacto (para verificar)
def xs_exact(a):
    """Los k elementos x_j = S_j / D como Fraction (recálculo exacto)."""
    k, A = len(a), sum(a)
    D = 2 ** A - 3 ** k
    s, e = 0, 0
    for i in range(k):                        # S_0 por la definición
        s += 3 ** (k - 1 - i) * 2 ** e
        e += a[i]
    out = []
    for j in range(k):                        # S_{j+1} = (3 S_j + D) / 2^{a_j}, división exacta
        out.append(Fraction(s, D))
        q, r = divmod(3 * s + D, 2 ** a[j])
        assert r == 0
        s = q
    return out


def christoffel(k, A):
    """Composición de Christoffel (inferior) de A en k partes: a_j = ⌊(j+1)A/k⌋ - ⌊jA/k⌋."""
    return [((j + 1) * A) // k - (j * A) // k for j in range(k)]


def fi_value(k, A):
    """Valor de Fernández–Ibáñez: C(chr) = Σ_{j=1}^{k} 2^{⌊(j-1)A/k⌋} 3^{k-j}; máximo de min_j S_j."""
    return sum(2 ** (((j - 1) * A) // k) * 3 ** (k - j) for j in range(1, k + 1))


# ---------------------------------------------------------------- flotante vectorizado
def xmin_float(a, c3D):
    """x_min de una palabra (array int) con la fórmula del camino; c3D = 3^k/(3D) en float."""
    k = len(a)
    P = np.concatenate(([0], np.cumsum(np.concatenate((a, a)))))[:2 * k]
    G = P - np.arange(2 * k) * L23
    top = G.max()
    w = np.exp2(G - top)
    cs = np.concatenate(([0.0], np.cumsum(w)))
    W = cs[k:2 * k] - cs[0:k]               # Σ_{m=j}^{j+k-1} 2^{G_m - top}
    with np.errstate(over="ignore"):         # en los puntos hondos x_j = inf: no afecta al mínimo
        x = c3D * W * np.exp2(top - G[:k])
    return x.min()


def c3D_of(k, A):
    return float(Fraction(3 ** k, 3 * (2 ** A - 3 ** k)))


def disc(a):
    k = len(a)
    G = np.concatenate(([0], np.cumsum(a)[:-1])) - np.arange(k) * L23
    return G.max() - G.min()


def ham(a, ch):
    a = np.asarray(a); ch = np.asarray(ch); k = len(a)
    return min(int((np.roll(a, r) != ch).sum()) for r in range(k))


def is_rotation(a, b):
    k = len(a)
    return any(list(a[r:]) + list(a[:r]) == list(b) for r in range(k))


# ---------------------------------------------------------------- modo exhaustivo
def exhaust_case(k, A, chunk=1_000_000):
    D = 2 ** A - 3 ** k
    N = math.comb(A - 1, k - 1)
    pw3 = np.array([3.0 ** (k - 1 - i) for i in range(k)])
    allx = np.empty(N); alla = np.empty((N, k), dtype=np.uint8)
    it = itertools.combinations(range(1, A), k - 1)
    pos = 0
    while pos < N:
        block = list(itertools.islice(it, chunk))
        cuts = np.array(block, dtype=np.int64).reshape(len(block), k - 1)
        P = np.concatenate((np.zeros((len(block), 1), np.int64), cuts), axis=1)   # sumas parciales p_i
        a = np.diff(np.concatenate((P, np.full((len(block), 1), A)), axis=1), axis=1)
        x = (np.exp2(P) * pw3).sum(axis=1) / float(D)   # x_0 (error relativo ~1e-15)
        xm = x.copy()
        for j in range(k - 1):                          # x_{j+1} = (3 x_j + 1) / 2^{a_j}
            x = (3 * x + 1) / np.exp2(a[:, j])
            np.minimum(xm, x, out=xm)
        allx[pos:pos + len(block)] = xm; alla[pos:pos + len(block)] = a
        pos += len(block)
    imax = int(allx.argmax()); M = allx[imax]
    ch = christoffel(k, A)
    best = [int(v) for v in alla[imax]]
    # verificación exacta del máximo contra Fernández–Ibáñez
    exact = min(xs_exact(best)); fi = Fraction(fi_value(k, A), D)
    nmax = int((allx >= M * (1 - 1e-12)).sum())
    res = dict(k=k, A=A, N=N, max=M, exact_ok=(exact == fi), chr_ok=is_rotation(best, ch), nmax=nmax,
               approx=k / (3 * math.log(2 ** A / 3 ** k)))
    # segundo mejor valor (fuera de la clase de rotación del máximo)
    xs_sorted = np.unique(np.round(allx / M, 12))[::-1]
    res['second'] = float(xs_sorted[1]) if len(xs_sorted) > 1 else None
    rows = []
    G_all = None
    for th in THETAS:
        sel = np.nonzero(allx >= th * M)[0]
        sub = alla[sel].astype(np.int64)
        Pp = np.concatenate((np.zeros((len(sel), 1)), np.cumsum(sub, axis=1)[:, :-1]), axis=1)
        G = Pp - np.arange(k) * L23
        d = G.max(axis=1) - G.min(axis=1)
        samp = sel if len(sel) <= 20000 else np.random.default_rng(1).choice(sel, 20000, replace=False)
        hs = [ham(alla[s], ch) for s in samp]
        rows.append((th, len(sel), len(sel) / N, float(d.mean()), float(d.max()), max(hs), float(np.mean(hs))))
    dall = None
    return res, rows


def mode_exhaust():
    cases = [(5, 8), (7, 12), (10, 16), (12, 20), (15, 24), (17, 27), (17, 28), (18, 29)]
    for k, A in cases:
        res, rows = exhaust_case(k, A)
        print(f"\n(k,A)=({k},{A})  palabras={res['N']}  max x_min={res['max']:.6g}  k/(3Λ)={res['approx']:.6g}  "
              f"exacto=FI:{res['exact_ok']}  Christoffel:{res['chr_ok']}  #palabras en el máximo={res['nmax']}  "
              f"segundo/max={res['second']:.4f}", flush=True)
        print("   θ        #palabras   fracción    δ medio  δ máx  ham máx  ham medio")
        for th, n, f, dm, dM, hM, hm in rows:
            print(f"   {th:<8g} {n:>10d}  {f:9.3e}   {dm:6.2f}  {dM:6.2f}  {hM:5d}   {hm:6.2f}", flush=True)


# ---------------------------------------------------------------- construcción explícita
def excursion_word(k, A, frac):
    """Christoffel con un bloque de largo L = frac·k reemplazado por (1,1,...,1,2,2,...,2) de igual suma:
    el camino baja ~0,24·L y vuelve. Misma (k, A)."""
    ch = christoffel(k, A)
    L = max(2, int(frac * k))
    seg = sum(ch[:L])
    v = seg - L; u = L - v                    # u unos, v doses
    assert u >= 0 and v >= 0 and all(t in (1, 2) for t in ch)
    return [1] * u + [2] * v + ch[L:]


def random_block_word(k, A, frac, rng):
    """Christoffel con un bloque de largo L = frac·k reemplazado por una permutación al azar de sus mismas partes,
    rotada dentro del bloque (lema del ciclo) para que el camino del bloque no supere su punto de partida.
    Hay ~ C(L, #unos)/L bloques así: una cantidad exponencial en k."""
    ch = christoffel(k, A)
    L = max(2, int(frac * k))
    blk = ch[:L]; rng.shuffle(blk)
    G = np.concatenate(([0.0], np.cumsum(np.array(blk) - L23)))[:L]
    r = int(G.argmax())
    return blk[r:] + blk[:r] + ch[L:]


def mode_construct():
    print("Christoffel + una excursión (bloque de unos y luego doses) — misma (k, A)")
    print("   k      A      frac   x_min/max     δ      ham")
    for k, A in [(41, 65), (53, 85), (306, 485), (665, 1055), (15601, 24727), (79335, 125743)]:
        c3D = c3D_of(k, A)
        M = xmin_float(np.array(christoffel(k, A)), c3D)
        for frac in [0.1, 0.5, 0.9]:
            w = excursion_word(k, A, frac)
            assert sum(w) == A and len(w) == k
            r = xmin_float(np.array(w), c3D) / M
            h = ham(w, christoffel(k, A)) if k <= 20000 else -1
            print(f"   {k:<6d} {A:<6d} {frac:<5}  {r:9.4f}  {disc(np.array(w)):8.1f}  {h:6d}", flush=True)
    print("\nChristoffel + un bloque al azar que no supera la cima (20 muestras por caso: peor x_min/max, δ y ham medios)")
    print("   k      A      frac   peor x_min/max   δ medio   ham medio")
    rng = random.Random(5)
    for k, A in [(306, 485), (665, 1055), (15601, 24727)]:
        c3D = c3D_of(k, A); ch = christoffel(k, A)
        M = xmin_float(np.array(ch), c3D)
        for frac in [0.1, 0.5, 0.9]:
            rs, ds, hs = [], [], []
            for _ in range(20):
                w = random_block_word(k, A, frac, rng)
                assert sum(w) == A and len(w) == k
                rs.append(xmin_float(np.array(w), c3D) / M); ds.append(disc(np.array(w)))
                hs.append(ham(w, ch) if k <= 1000 else -1)
            print(f"   {k:<6d} {A:<6d} {frac:<5}  {min(rs):10.4f}     {np.mean(ds):8.1f}  {np.mean(hs):8.1f}", flush=True)


# ---------------------------------------------------------------- MCMC
def mode_mcmc(steps_per_k=3000, seed=7):
    """Metrópolis uniforme sobre {a : x_min(a) >= θ·max}: mover una unidad de a_i a a_j (propuesta simétrica)."""
    rng = random.Random(seed)
    print("Muestreo uniforme (MCMC) del conjunto {x_min >= θ·max}; arranca en Christoffel")
    print("   k     A      θ       acept   δ medio  δ máx   ham medio  ham/k")
    for k, A in [(41, 65), (53, 85), (306, 485), (665, 1055)]:
        c3D = c3D_of(k, A); ch = christoffel(k, A)
        M = xmin_float(np.array(ch), c3D)
        for th in [0.9, 0.5, 0.1, 0.01, 1e-3]:
            a = np.array(ch, dtype=np.int64); acc = 0; ds = []; hs = []
            steps = steps_per_k * k if k < 300 else 400 * k
            for s in range(steps):
                i = rng.randrange(k); j = rng.randrange(k)
                if i == j or a[i] == 1: continue
                a[i] -= 1; a[j] += 1
                if xmin_float(a, c3D) >= th * M: acc += 1
                else: a[i] += 1; a[j] -= 1
                if s > steps // 2 and s % (steps // 40) == 0:
                    ds.append(disc(a)); hs.append(ham(a, ch))
            print(f"   {k:<5d} {A:<5d} {th:<7g} {acc/steps:6.3f}  {np.mean(ds):7.2f} {max(ds):6.2f}   "
                  f"{np.mean(hs):8.1f}  {np.mean(hs)/k:5.2f}", flush=True)


# ---------------------------------------------------------------- palabras al azar
def mode_random(n=2000, seed=11):
    """Distribución de x_min/max para composiciones uniformes al azar: ¿qué fracción supera θ?"""
    rng = np.random.default_rng(seed)
    print("Composiciones uniformes al azar (n = %d por caso): cuantiles de x_min/max y fracción >= θ" % n)
    print("   k       A       mediana     cuantil 0,99   máximo     " + "  ".join(f">={t:g}" for t in THETAS))
    for k, A in [(41, 65), (306, 485), (665, 1055), (15601, 24727), (79335, 125743)]:
        c3D = c3D_of(k, A); M = xmin_float(np.array(christoffel(k, A)), c3D)
        m = n if k < 20000 else n // 4
        r = []
        for _ in range(m):
            cuts = np.sort(rng.choice(np.arange(1, A), k - 1, replace=False))
            a = np.diff(np.concatenate(([0], cuts, [A])))
            r.append(xmin_float(a, c3D) / M)
        r = np.array(r)
        print(f"   {k:<7d} {A:<7d} {np.median(r):9.3e}   {np.quantile(r, 0.99):9.3e}   {r.max():9.3e}   "
              + "  ".join(f"{(r >= t).mean():6.3f}" for t in THETAS), flush=True)


# ---------------------------------------------------------------- situación real
def chr_estimate(k, A, eps):
    """C(chr)/D para gcd(A,k)=1 sin sumar k términos: C/3^{k-1} = Σ_j 2^{-{(j-1)A/k}} 2^{(j-1)ε/k} y las partes
    fraccionarias recorren r/k, r < k; el factor de deriva está en [1, 2^ε]. Devuelve el valor con deriva 1."""
    import mpmath as mp
    assert math.gcd(A, k) == 1
    s = mp.mpf(1) / 2 / (1 - mp.power(2, -mp.mpf(1) / k))   # Σ_{r<k} 2^{-r/k}
    return s / (3 * (mp.power(2, eps) - 1))


def mode_real():
    import mpmath as mp
    mp.mp.dps = 60
    l = mp.log(3) / mp.log(2)
    # fracciones continuas de log2 3 y semiconvergentes por arriba (p/q > log2 3: A = p, k = q)
    cf = []; y = l
    for _ in range(40):
        cf.append(int(mp.floor(y))); y = 1 / (y - mp.floor(y))
    p0, q0, p1, q1 = 1, 0, cf[0], 1
    convs = [(p1, q1)]
    for t in cf[1:]:
        p0, q0, p1, q1 = p1, q1, t * p1 + p0, t * q1 + q0
        convs.append((p1, q1))
    cands = set()
    for n in range(1, len(convs)):
        pm, qm = convs[n - 1]; t = cf[n + 1] if n + 1 < len(cf) else 1
        pn, qn = convs[n]
        for s in range(0, t + 1):                 # semiconvergentes entre convs[n-1] y convs[n+1]
            cands.add((pm + s * pn, qm + s * qn))
    print("cf(log2 3) =", cf[:20])
    print("Semiconvergentes por arriba (A/k > log2 3) con 10^9 <= k <= 10^14; max ≈ 1/(2^{A/k}-3) (cota FI)")
    print("   (cota = 1/(2^{A/k}-3) de FI; real = C(chr)/D estimado, error relativo <= 2^ε - 1 ~ 1e-11)")
    print("   k                  A                  ε=A-k·log2 3     cota FI     max real    θ(cota)    θ(real)")
    V = mp.mpf(2) ** 71
    rows = []
    for A, k in sorted(cands, key=lambda t: t[1]):
        if not (10 ** 9 <= k <= 10 ** 14): continue
        eps = A - k * l
        if eps <= 0: continue
        mx = 1 / (mp.power(2, mp.mpf(A) / k) - 3)
        re = chr_estimate(k, A, eps)
        rows.append((k, A, eps, mx))
        print(f"   {k:<18d} {A:<18d} {mp.nstr(eps, 6):<16} {mp.nstr(mx, 6):<11} {mp.nstr(re, 6):<11} "
              f"{mp.nstr(V / mx, 4):<10} {mp.nstr(V / re, 4)}")
    # umbral: max ≥ 2^71  ⟺  ε ≲ k / (3 ln 2 · 2^71)
    print("\nPara k ~ 7,2·10^10: ε necesario ≲", mp.nstr(mp.mpf(72057431991) / (3 * mp.log(2) * V), 6))


# ---------------------------------------------------------------- chequeo exacto
def mode_check():
    # 1) FI: el máximo exhaustivo coincide con C(chr)/D, para k chicos con Fraction pura
    for k, A in [(5, 8), (7, 12), (8, 13), (10, 16)]:
        best = max((min(xs_exact(list(c))), c) for c in
                   ([b - a for a, b in zip((0,) + cu, cu + (A,))] for cu in itertools.combinations(range(1, A), k - 1)))
        print(f"({k},{A}) max exacto = {float(best[0]):.6f}  FI = {fi_value(k, A)/(2**A-3**k):.6f}  "
              f"Christoffel: {is_rotation(best[1], christoffel(k, A))}")
    # 2) la fórmula flotante del camino coincide con el valor exacto en palabras al azar
    rng = random.Random(3); worst = 0
    for k, A in [(41, 65), (53, 85), (306, 485), (665, 1055), (15601, 24727)]:
        c3D = c3D_of(k, A)
        for _ in range(5):
            cuts = sorted(rng.sample(range(1, A), k - 1)); a = [b - c for c, b in zip([0] + cuts, cuts + [A])]
            ex = float(min(xs_exact(a))); fl = xmin_float(np.array(a), c3D)
            worst = max(worst, abs(fl / ex - 1))
        for frac in [0.1, 0.5, 0.9]:
            w = excursion_word(k, A, frac)
            ex = float(min(xs_exact(w)) / min(xs_exact(christoffel(k, A))))
            fl = xmin_float(np.array(w), c3D) / xmin_float(np.array(christoffel(k, A)), c3D)
            print(f"   excursión ({k},{A}) frac={frac}: x_min/max exacto={ex:.6f}  flotante={fl:.6f}")
    print("error relativo máximo flotante vs exacto (palabras al azar):", worst)
    # 3) la estimación de C(chr)/D usada en el modo real, contra el valor exacto
    import mpmath as mp
    mp.mp.dps = 50
    for k, A in [(41, 65), (306, 485), (15601, 24727)]:
        ex = Fraction(fi_value(k, A), 2 ** A - 3 ** k)
        eps = A - k * mp.log(3) / mp.log(2)
        print(f"   ({k},{A}) C(chr)/D exacto = {float(ex):.10g}  estimación = {mp.nstr(chr_estimate(k, A, eps), 10)}"
              f"  cota FI = {mp.nstr(1 / (mp.power(2, mp.mpf(A) / k) - 3), 10)}")


if __name__ == "__main__":
    {"exhaust": mode_exhaust, "construct": mode_construct, "mcmc": mode_mcmc, "random": mode_random,
     "real": mode_real, "check": mode_check}[sys.argv[1]]()
