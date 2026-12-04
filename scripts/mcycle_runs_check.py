"""Chequeo numérico (post-ronda 17): identidad por tramos y cota de dos tramos cortos, sobre ciclos de 3x+d.

Mapa acelerado T_d(x) = x/2 (par), (3x+d)/2 (impar). Para un ciclo con tramos impares k_i que arrancan en n_i:
  1 + E = 2^{K+L}/3^K = ∏_i (1 + a_i d / n_i),  a_i = 1 − (2/3)^{k_i}   (identidad exacta)
  n_i ≥ 2^{k_i} − d  (integralidad: 2^{k_i} | n_i + d)
  x·E ≥ d(1 − (2/3)^K) para todo impar x del ciclo
Cota: si j es el tramo más corto y C = ∏_{i≠j}(1 + d/(2^{k_i} − d)) − 1, entonces
  E · (1 − a_j (1 + C)/(1 − θ)) ≤ C,  θ = (2/3)^K   (cuando el factor es positivo).
Uso: python3 scripts/mcycle_runs_check.py [DMAX]
"""
import sys
from fractions import Fraction as F

def cycles(d, bound=20000):
    seen = set(); out = []
    for s in range(1, bound, 2):
        if s % 3 == 0: continue
        x = s; path = []; pos = {}
        for _ in range(5000):
            if x in pos:
                cyc = path[pos[x]:]
                key = min(cyc)
                if key not in seen:
                    seen.add(key); out.append(cyc)
                break
            if x in seen: break
            pos[x] = len(path); path.append(x)
            x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
            if x > 10**12: break
    return out

def runs(cyc):
    # rotar para empezar en un impar precedido por un par
    m = len(cyc)
    st = next(i for i in range(m) if cyc[i] % 2 == 1 and cyc[i - 1] % 2 == 0) if any(c % 2 == 0 for c in cyc) else 0
    c = cyc[st:] + cyc[:st]
    R = []; i = 0
    while i < m:
        if c[i] % 2 == 1:
            n = c[i]; k = 0
            while i < m and c[i] % 2 == 1: k += 1; i += 1
            R.append((n, k))
        else: i += 1
    K = sum(1 for x in c if x % 2); L = m - K
    return R, K, L, c

DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 60
tot = bad_id = bad_int = bad_x = bad_bound = 0
for d in range(1, DMAX + 1, 2):
    if d % 3 == 0: continue
    for cyc in cycles(d):
        R, K, L, c = runs(cyc)
        if not R: continue
        tot += 1
        E = F(2 ** (K + L), 3 ** K) - 1
        prod = F(1)
        for n, k in R: prod *= 1 + (1 - F(2, 3) ** k) * d / n
        if prod != E + 1: bad_id += 1
        if any(n < 2 ** k - d for n, k in R): bad_int += 1
        th = F(2, 3) ** K
        if any(x * E < d * (1 - th) for x in c if x % 2): bad_x += 1
        if len(R) >= 2:
            j = min(range(len(R)), key=lambda i: R[i][1])
            C = F(1)
            for i, (n, k) in enumerate(R):
                if i != j: C *= 1 + F(d, 2 ** k - d) if 2 ** k > d else 10 ** 9
            C -= 1
            aj = 1 - F(2, 3) ** R[j][1]
            fac = 1 - aj * (1 + C) / (1 - th)
            if fac > 0 and E * fac > C: bad_bound += 1
print(f"ciclos={tot}  identidad falla={bad_id}  integralidad falla={bad_int}  x·E falla={bad_x}  cota falla={bad_bound}")
