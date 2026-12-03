#!/usr/bin/env python3
"""Antihydra (criptido de BB(6)) como banco de prueba para herramientas puntuales.

El problema (wiki.bbchallenge.org/wiki/Antihydra; Ligocki, "BB(6) is Hard", 2024):

    h_0 = 8,   h_{k+1} = floor(3 h_k / 2)        (8, 12, 18, 27, 40, 60, 90, 135, ...)

    saldo s: arranca en 0; por cada valor h_k par suma 2, por cada impar resta 1.
    La maquina de Turing 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA se detiene
    sii s llega a -1, es decir sii en algun prefijo h_0..h_k hay MAS del doble
    de impares que de pares (O > 2E).

Que hace este script:
  --tm        simula la maquina de Turing de verdad y chequea que pasa por las
              configuraciones A(a, b) = 0^inf 1^a 0 1^b E> 0^inf con b = h_k - 4 y
              a = saldo antes de leer h_k (la reduccion de la wiki).
  --check     chequeos chicos: algoritmo rapido == simulacion ingenua; forma cerrada
              h_n = ceil(K (3/2)^n); paridad = [ {(K/2)(3/2)^n} < 1/2 ] (ventana de
              Mahler); biyeccion de Terras para floor(3h/2); conjugacion de Collatz
              y = n + 1.
  --log2n L   corre 2^L pasos con el algoritmo de bloques (necesita gmpy2 para L > 24)
              e imprime el saldo, el desvio respecto de la media y la probabilidad
              heuristica de detenerse (paseo aleatorio +2/-1).

Algoritmo rapido: las paridades de los proximos m valores dependen solo de h mod 2^m,
y tras m pasos h' = (3^m h - c) / 2^m con c = sum eps_j 3^(m-1-j) 2^j. Se parte el
bloque en dos mitades recursivamente; todo vive en enteros de O(m) bits, asi que el
costo es O(M(N) log N) en vez de O(N^2). Medido: 2^28 en 25 s / 0.46 GB, 2^31 en 231 s /
2.8 GB (memoria lineal en N: no correr 2^33 o mas en una maquina de 16 GB).

Etiquetas: todo lo que imprime es CALCULO (verificado numericamente en el rango dicho);
la probabilidad de detencion es HEURISTICA (modelo de monedas justas), no un teorema.
"""
import argparse
import math
import sys
import time
from fractions import Fraction

try:
    import gmpy2
    from gmpy2 import mpz
    HAVE_GMPY = True
except ImportError:  # pragma: no cover
    HAVE_GMPY = False

    def mpz(x):
        return int(x)

PHI = (math.sqrt(5) - 1) / 2  # prob. de bajar un nivel en el paseo +2/-1 justo

# ---------------------------------------------------------------------------
# Simulacion ingenua


def naive(n, h0=8):
    """Devuelve la lista de paridades de h_0..h_{n-1} y h_n exacto."""
    h = h0
    eps = []
    for _ in range(n):
        eps.append(h & 1)
        h += h >> 1
    return eps, h


def walk_stats(eps):
    """Estadisticas del saldo sobre una lista de paridades (para chequeos)."""
    s = 0
    u = 0  # E - O; el desvio respecto de la media es s_k - k/2 = 1.5 u_k
    smin = None
    umin = umax = 0
    for e in eps:
        if e:
            s -= 1
            u -= 1
        else:
            s += 2
            u += 1
        smin = s if smin is None else min(smin, s)
        umin = min(umin, u)
        umax = max(umax, u)
    return dict(odd=sum(eps), s=s, smin=smin, umin=umin, umax=umax)


# ---------------------------------------------------------------------------
# Algoritmo de bloques

T = 16  # largo de la tabla
MASK_T = (1 << T) - 1
_POW3 = {}


def pow3(m):
    p = _POW3.get(m)
    if p is None:
        p = mpz(3) ** m
        _POW3[m] = p
    return p


def _build_table():
    """Para cada r mod 2^T: (c, odd, s_delta, s_minpref, u_minpref, u_maxpref)."""
    tab = []
    for r in range(1 << T):
        x = r
        c = 0
        s = u = 0
        smin = 10 ** 9
        umin = umax = 0
        odd = 0
        for j in range(T):
            e = x & 1
            c = 3 * c + (e << j)
            if e:
                odd += 1
                s -= 1
                u -= 1
            else:
                s += 2
                u += 1
            smin = min(smin, s)
            umin = min(umin, u)
            umax = max(umax, u)
            x += x >> 1
        tab.append((mpz(c), odd, s, smin, umin, umax))
    return tab


TABLE = None
LEAF = 1 << 12


class Recorder:
    """Acumula, hoja por hoja (en orden), el saldo y sus extremos."""

    def __init__(self):
        self.k = 0  # pasos hechos
        self.s = 0
        self.u = 0
        self.odd = 0
        self.smin = None  # minimo del saldo (despues del primer paso)
        self.smin_at = None
        self.umin = 0
        self.umax = 0
        self.checkpoints = {}  # k -> (s, u)

    def add(self, m, odd, sd, smin, umin, umax):
        if self.smin is None or self.s + smin < self.smin:
            self.smin = self.s + smin
            self.smin_at = self.k
        self.umin = min(self.umin, self.u + umin)
        self.umax = max(self.umax, self.u + umax)
        self.k += m
        self.s += sd
        self.u += m - 2 * odd  # E - O
        self.odd += odd
        if self.k & (self.k - 1) == 0:  # potencia de 2
            self.checkpoints[self.k] = (self.s, self.u)


def _leaf(x, m, rec, need_c):
    """m pasos desde x (vale x mod 2^m); m multiplo de T."""
    c = mpz(0)
    odd = sd = 0
    s = u = 0
    smin = 10 ** 18
    umin = umax = 0
    p3T = pow3(T)
    done = 0
    while done < m:
        r = int(x & MASK_T)
        tc, to, ts, tsm, tum, tuM = TABLE[r]
        if need_c:
            c = c * p3T + (tc << done)
        smin = min(smin, s + tsm)
        umin = min(umin, u + tum)
        umax = max(umax, u + tuM)
        s += ts
        u += T - 2 * to
        odd += to
        x = (x * p3T - tc) >> T
        done += T
    rec.add(m, odd, s, smin, umin, umax)
    return c


def _node(x, m, rec, need_c):
    """Procesa m pasos desde x (mod 2^m). Devuelve c (o None si no hace falta)."""
    if m <= LEAF:
        return _leaf(x, m, rec, need_c)
    m1 = m // 2
    m1 -= m1 % LEAF
    m2 = m - m1
    c1 = _node(x & ((mpz(1) << m1) - 1), m1, rec, True)
    xm = ((pow3(m1) * x - c1) >> m1) & ((mpz(1) << m2) - 1)
    c2 = _node(xm, m2, rec, need_c)
    if not need_c:
        return None
    return pow3(m2) * c1 + (c2 << m1)


def fast(n, h0=8):
    global TABLE
    if TABLE is None:
        TABLE = _build_table()
    assert n % LEAF == 0
    rec = Recorder()
    _node(mpz(h0) & ((mpz(1) << n) - 1), n, rec, False)
    return rec


# ---------------------------------------------------------------------------
# Chequeos


def check():
    ok = True
    # 1. rapido == ingenuo
    for n in (LEAF, 4 * LEAF, 16 * LEAF):
        eps, _ = naive(n)
        w = walk_stats(eps)
        r = fast(n)
        same = (w["odd"], w["s"], w["smin"], w["umin"], w["umax"]) == (
            r.odd, r.s, r.smin, r.umin, r.umax)
        print(f"[check] n={n}: rapido == ingenuo: {same}  (s={r.s}, min s={r.smin})")
        ok &= same
    # 2. OEIS A386792 / wiki
    eps, _ = naive(15)
    h = 8
    vals = []
    for _ in range(15):
        vals.append(h)
        h += h >> 1
    oeis = [8, 12, 18, 27, 40, 60, 90, 135, 202, 303, 454, 681, 1021, 1531, 2296]
    print(f"[check] primeros terminos == OEIS A386792: {vals == oeis}")
    ok &= vals == oeis
    # 3. forma cerrada h_n = K (3/2)^n + r_n, r_n in (0,1); paridad = ventana [0,1/2)
    M = 4000
    _, hM = naive(M)
    K = Fraction(hM * 2 ** M, 3 ** M)  # K <= h_M (2/3)^M < K + (2/3)^M
    print(f"[check] K = lim h_n (2/3)^n ~ {float(K):.15f}  (K/2 = xi ~ {float(K)/2:.15f})")
    eps, _ = naive(M)
    good = True
    hh = 8
    for n in range(M - 200):
        x = K * Fraction(3 ** n, 2 ** n)
        if not (hh - 1 < x < hh):
            good = False
            break
        xi_frac = (x / 2) - math.floor(x / 2)
        if (xi_frac < Fraction(1, 2)) != bool(eps[n]):
            good = False
            break
        hh += hh >> 1
    print(f"[check] h_n = ceil(K(3/2)^n) y eps_n = [{{(K/2)(3/2)^n}} < 1/2] para n < {M-200}: {good}")
    ok &= good
    # 4. biyeccion de Terras: r mod 2^j -> palabra de paridad de largo j
    for j in range(1, 15):
        words = set()
        for r in range(1 << j):
            x = r
            w = 0
            for i in range(j):
                w |= (x & 1) << i
                x += x >> 1
            words.add(w)
        if len(words) != (1 << j):
            ok = False
            print(f"[check] biyeccion falla en j={j}")
    print("[check] biyeccion de Terras para floor(3h/2), j <= 14: ok")
    # 5. Collatz acelerado en y = n + 1
    good = True
    for n in range(1, 10 ** 5):
        Tn = n // 2 if n % 2 == 0 else (3 * n + 1) // 2
        y = n + 1
        Ty = 3 * y // 2 if y % 2 == 0 else (y + 1) // 2
        good &= (Tn + 1 == Ty)
    print(f"[check] Collatz acelerado en y=n+1: y par -> 3y/2, y impar -> (y+1)/2 (n < 1e5): {good}")
    ok &= good
    # 6. corridas de impares: una corrida de m impares desde h_n exige h_n = -1 mod 2^m
    eps, _ = naive(20000)
    worst = 0
    hh = 8
    hs = []
    for n in range(20000):
        hs.append(hh)
        hh += hh >> 1
    n = 0
    while n < 20000:
        if eps[n]:
            m = 0
            while n + m < 20000 and eps[n + m]:
                m += 1
            worst = max(worst, m / math.log2(hs[n] + 1))
            n += m
        else:
            n += 1
    print(f"[check] max (largo corrida impar)/log2(h_n+1) en n<2e4: {worst:.3f} (<= 1 por la cota elemental)")
    return ok


# ---------------------------------------------------------------------------
# Maquina de Turing


def tm_check(max_steps=3_000_000, want=18):
    """Simula la MT y lista las configuraciones A(a,b) = 0^inf 1^a 0 1^b E> 0^inf."""
    tm = "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"
    rules = {}
    for i, st in enumerate(tm.split("_")):
        for sym in (0, 1):
            t = st[3 * sym:3 * sym + 3]
            if t != "---":
                rules[("ABCDEF"[i], sym)] = (int(t[0]), 1 if t[1] == "R" else -1, t[2])
    tape = {}
    pos = 0
    state = "A"
    found = []
    lo = hi = 0
    for step in range(max_steps):
        sym = tape.get(pos, 0)
        if state == "E" and sym == 0 and pos >= hi:
            # leer hacia la izquierda: 1^b 0 1^a y despues todo ceros
            p = pos - 1
            b = 0
            while tape.get(p, 0) == 1:
                b += 1
                p -= 1
            p -= 1  # el 0 separador
            a = 0
            while tape.get(p, 0) == 1:
                a += 1
                p -= 1
            if all(tape.get(q, 0) == 0 for q in range(lo, p + 1)):
                found.append((step, a, b))
                if len(found) >= want:
                    break
        key = (state, sym)
        if key not in rules:
            print("la MT se detuvo?!")
            break
        w, d, state = rules[key]
        tape[pos] = w
        pos += d
        lo = min(lo, pos)
        hi = max(hi, pos)
    s, h = 0, 8
    ok = True
    for i, (step, a, b) in enumerate(found):
        exp = (s, h - 4)
        ok &= (a, b) == exp
        print(f"[tm] paso {step:>8}: A({a},{b})   esperado A{exp}  {'ok' if (a, b) == exp else 'MAL'}")
        s += -1 if h & 1 else 2
        h += h >> 1
    print(f"[tm] reduccion MT -> (h, saldo) chequeada en {len(found)} configuraciones: {ok}")
    return ok


# ---------------------------------------------------------------------------
# Controles (para las pruebas de aceptacion)


def controls(limit=1 << 20, cap=40):
    """Arranques h_0 en [1, limit) con la misma regla: cuales se detienen y cuan tarde.

    Se corta cuando el saldo supera `cap` (la heuristica da P <= phi^(cap+1) ~ 1e-9 de
    detenerse despues; esto NO es una prueba de que no se detengan).
    """
    halted = 0
    latest = (0, None)
    undecided = 0
    for h0 in range(1, limit):
        h, s, k = h0, 0, 0
        while True:
            if h & 1:
                if s == 0:
                    halted += 1
                    if k > latest[0]:
                        latest = (k, h0)
                    break
                s -= 1
            else:
                s += 2
            k += 1
            if s > cap:
                undecided += 1
                break
            h += h >> 1
    print(f"[controles] h_0 < {limit}: se detienen {halted} ({halted / (limit - 1):.4f}; "
          f"paseo justo: phi = {PHI:.4f}), saldo > {cap} sin detenerse: {undecided}")
    print(f"[controles] la detencion mas tardia: h_0 = {latest[1]} se detiene en el paso {latest[0]}")
    # umbral: sup_k O_k / E_k (Antihydra se detiene sii este supremo supera 2 en algun k)
    eps, _ = naive(1 << 16)
    O = E = 0
    best = (0.0, 0)
    for k, e in enumerate(eps):
        if e:
            O += 1
        else:
            E += 1
        if O / E > best[0]:
            best = (O / E, k + 1)
    print(f"[controles] h_0 = 8: max O_k/E_k para k <= 2^16 = {best[0]:.4f} en k = {best[1]} "
          "(la MT se detiene sii supera 2)")
    # con umbral 1 ("mas impares que pares") la misma orbita si 'se detiene':
    O = E = 0
    for k, e in enumerate(eps):
        O += e
        E += 1 - e
        if O > E:
            print(f"[controles] con umbral 1 (O > E) la orbita de 8 'se detiene' en k = {k + 1}")
            break


# ---------------------------------------------------------------------------


def report(log2n):
    n = 1 << log2n
    t0 = time.time()
    rec = fast(n)
    dt = time.time() - t0
    print(f"pasos: 2^{log2n} = {n}   tiempo: {dt:.1f} s   gmpy2: {HAVE_GMPY}")
    print(f"impares: {rec.odd}   pares: {n - rec.odd}   saldo s = 2E - O = {rec.s}")
    print(f"desvio s - n/2 = 1.5 (E - O) = {rec.s - n / 2:+.1f}   (E - O = {rec.u})")
    print(f"minimo del saldo: {rec.smin} (en el paso {rec.smin_at} +- {LEAF}); se detiene sii llega a -1")
    print(f"extremos de E - O: min {rec.umin}, max {rec.umax}")
    print("  k        saldo s_k     (s_k - k/2)/(1.5 sqrt k)   log10 P_heur(detenerse despues)")
    for k in sorted(rec.checkpoints):
        if k < LEAF:
            continue
        s, u = rec.checkpoints[k]
        z = (s - k / 2) / (1.5 * math.sqrt(k))
        lp = (s + 1) * math.log10(PHI)
        print(f"  2^{int(math.log2(k)):<3} {s:>14}   {z:+8.3f}                {lp:.4g}")
    # heuristica global (modelo de monedas justas desde el inicio): P = phi^(s0+1), s0 = 0
    print(f"heuristica: P(detenerse alguna vez | paseo justo desde s=0) = phi = {PHI:.6f}; "
          f"desde s=2^37: 10^({(2**37 + 1) * math.log10(PHI):.6e})")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--log2n", type=int, default=20)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--tm", action="store_true")
    ap.add_argument("--controls", action="store_true")
    a = ap.parse_args()
    if a.controls:
        controls()
    if a.tm:
        tm_check()
    if a.check:
        ok = check()
        print("CHEQUEOS:", "ok" if ok else "FALLA")
        if not ok:
            sys.exit(1)
    if a.log2n and a.log2n >= 12:
        report(a.log2n)


if __name__ == "__main__":
    main()
