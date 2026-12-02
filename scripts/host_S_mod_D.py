"""Ronda 15: ¿S mod p (p | D = 2^A - 3^k) tiene algún sesgo sobre las palabras de un ciclo?

Ciclo de Syracuse con exponentes a_0..a_{k-1} >= 1, A = Σ a_i: n·D = S = Σ_i 3^{k-1-i} 2^{a_0+...+a_{i-1}}.
Recorremos todas las composiciones de A en k partes y medimos la distribución de S mod p contra la uniforme
(chi-cuadrado normalizado). También: cuántas palabras tienen D | S (ciclos enteros) y el mínimo de S mod D.
"""
import sys, itertools, math
from sympy import factorint

def comps(A, k):
    for cuts in itertools.combinations(range(1, A), k - 1):
        prev = 0; out = []
        for c in cuts + (A,): out.append(c - prev); prev = c
        yield out

def S_of(a, k):
    s = 0; e = 0
    for i in range(k):
        s += 3 ** (k - 1 - i) * 2 ** e; e += a[i]
    return s

for k, A in [(5, 8), (7, 12), (8, 13), (10, 16), (12, 20), (13, 21), (15, 24)]:
    D = 2 ** A - 3 ** k
    fac = factorint(D); N = math.comb(A - 1, k - 1)
    counts = {p: [0] * p for p in fac if p < 5000}
    div = 0
    for a in comps(A, k):
        s = S_of(a, k)
        if s % D == 0: div += 1
        for p in counts: counts[p][s % p] += 1
    line = f"k={k:2d} A={A:2d} D={D} = {dict(fac)}  palabras={N}  D|S: {div}"
    for p, c in counts.items():
        exp = N / p
        chi = sum((x - exp) ** 2 / exp for x in c) / (p - 1)   # ~1 si uniforme
        line += f"\n    p={p}: chi²/(p-1) = {chi:.2f}  min/max frecuencia relativa = {min(c)/exp:.2f}/{max(c)/exp:.2f}  residuo 0: {c[0]/exp:.2f}"
    print(line, flush=True)
