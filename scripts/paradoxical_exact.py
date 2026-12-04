"""Ronda 17: enumeración exacta de bloques paradójicos de Rozier–Terracol por tipo (j, k), con ramificación y poda.

Mapa acelerado T(y) = y/2 (par), (3y+1)/2 (impar). Si w es la palabra de los primeros k pasos de n (j impares),
T^k(n) = (3^j n + s_w)/2^k. Con D = 2^k − 3^j > 0:

    n es paradójico de tipo (j,k)  ⟺  T^k(n) ≥ n  ⟺  s_w = n·D + 2^k·t  con  t = T^k(n) − n ≥ 0.

(t = 0 es un ciclo.) Equivalente: n ≤ x_w = s_w/D y n ≡ x_w (mod 2^k).

Búsqueda: DFS sobre los bits de n (el prefijo de largo i fija n mod 2^i y los primeros i pasos). Se poda cuando el menor
n ≥ 1 de la clase supera la cota superior de x_w sobre todas las palabras que extienden el prefijo.

Además calcula el número esperado bajo el modelo "residuo uniforme": E = Σ_w x_w / 2^k = Σ_w s_w / (D·2^k)
(cada palabra aporta un paradójico con probabilidad ≈ x_w/2^k cuando x_w < 2^k).

Uso: python3 scripts/paradoxical_exact.py [j k ...]   (sin argumentos: tipos de la lista TIPOS)
     python3 scripts/paradoxical_exact.py --brute N    (fuerza bruta n ≤ N, para validar)
"""
import sys, time
from math import comb, log2

TIPOS = [(5, 8), (17, 27), (29, 46), (41, 65), (46, 73), (58, 92), (70, 111), (82, 130), (94, 149)]


def expected(j, k):
    """Σ_w s_w sobre palabras de largo k con j unos, por DP exacta; devuelve E = Σ s_w /(D 2^k)."""
    # s_w = Σ_m 3^{j-1-m} 2^{p_m}; DP sobre posiciones: (cantidad de palabras, suma de s) por (pos, unos)
    # recorrer de izquierda a derecha: s_{i+1} = 3 s_i + 2^i si impar.
    cnt = {0: 1}; tot = {0: 0}
    for i in range(k):
        nc, nt = {}, {}
        for a in cnt:
            # paso par
            if k - i - 1 >= j - a:
                nc[a] = nc.get(a, 0) + cnt[a]; nt[a] = nt.get(a, 0) + tot[a]
            if a < j:
                nc[a + 1] = nc.get(a + 1, 0) + cnt[a]
                nt[a + 1] = nt.get(a + 1, 0) + 3 * tot[a] + cnt[a] * 2 ** i
        cnt, tot = nc, nt
    D = 2 ** k - 3 ** j
    return tot[j] / (D * 2 ** k), cnt[j]


def enumerate_type(j, k, limit_nodes=10 ** 9):
    D = 2 ** k - 3 ** j
    assert D > 0
    p3 = [3 ** e for e in range(j + 1)]
    p2 = [2 ** e for e in range(k + 1)]
    # s'_max(rem_len, rem_ones) = 2^{rem_len - rem_ones} (3^{rem_ones} - 2^{rem_ones})
    found = []; nodes = 0
    stack = [(0, 0, 0, 0)]  # (i, a, r, s): n ≡ r (mod 2^i); T^i(n) = (3^a n + s)/2^i
    while stack:
        i, a, r, s = stack.pop(); nodes += 1
        if nodes > limit_nodes:
            raise RuntimeError("demasiados nodos")
        ro = j - a; rl = k - i
        bound_num = p3[ro] * s + p2[i] * p2[rl - ro] * (p3[ro] - p2[ro])  # cota de s_w
        nmin = r if r > 0 else p2[i]
        if nmin * D > bound_num:
            continue
        if i == k:
            # s_w = s exacta; contar n ≡ r (mod 2^k), 1 ≤ n ≤ s/D
            n = nmin
            while n * D <= s:
                found.append((n, (s - n * D) // p2[k]))
                n += p2[k]
            continue
        v = (p3[a] * r + s) >> i  # T^i(r) (r ≡ residuo; para r = 0 vale igual por linealidad mod 2)
        # hijos: n = r (paridad de v) y n = r + 2^i (paridad opuesta)
        for nr in (r, r + p2[i]):
            odd = ((p3[a] * nr + s) >> i) & 1
            if odd:
                if a < j:
                    stack.append((i + 1, a + 1, nr, 3 * s + p2[i]))
            else:
                if rl - 1 >= ro:
                    stack.append((i + 1, a, nr, s))
    return sorted(found), nodes


def T(y):
    return (3 * y + 1) // 2 if y & 1 else y // 2


def brute(N, kmax=200):
    """Para cada n ≤ N, todos los (j,k) con 3^j < 2^k y T^k(n) ≥ n."""
    res = {}
    for n in range(1, N + 1):
        y = n; a = 0
        for k in range(1, kmax + 1):
            if y & 1:
                a += 1
            y = T(y)
            if 3 ** a < 2 ** k and y >= n:
                res.setdefault((a, k), []).append(n)
            if y == 1 and n > 2:
                break
    return res


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--brute":
        N = int(sys.argv[2])
        r = brute(N)
        for (a, k), ns in sorted(r.items(), key=lambda t: (t[0][1], t[0][0])):
            ns2 = [n for n in ns if n > 2]
            if ns2:
                print(f"({a},{k}): {len(ns2)}  {ns2[:8]}")
        sys.exit()
    args = list(map(int, sys.argv[1:]))
    tipos = list(zip(args[::2], args[1::2])) if args else TIPOS
    print(f"{'(j,k)':>9} {'δ=k-j·log2(3)':>14} {'palabras':>10} {'E modelo':>10} {'exactos':>8} {'ciclos':>6} {'nodos':>10} {'s':>6}  ejemplos")
    for j, k in tipos:
        t0 = time.time()
        E, W = expected(j, k)
        f, nodes = enumerate_type(j, k)
        f = [(n, t) for n, t in f if n > 2]
        cyc = sum(1 for n, t in f if t == 0)
        print(f"{str((j,k)):>9} {k - j*log2(3):14.6f} {f'2^{log2(W):.1f}':>10} {E:10.4f} {len(f):8d} {cyc:6d} {nodes:10d} {time.time()-t0:6.1f}  {[n for n,_ in f[:6]]}", flush=True)
