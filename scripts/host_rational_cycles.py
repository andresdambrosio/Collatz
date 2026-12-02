"""Ronda 15: ¿las clases forzadas (Collatz/Forced/Certs.lean) distinguen enteros de fantasmas racionales?

Un ciclo entero primitivo de m -> m/2, 3m+d (d impar, 3 ∤ d, gcd(m_min, d) = 1) es un ciclo racional positivo de
3x+1 (x = m/d, denominador impar), o sea un punto 2-ádico periódico positivo. Miramos si cada ciclo pasa por cada
clase forzada A (residuos de x = m·d⁻¹ mod 2^k). Si un ciclo racional positivo evita A, el teorema forced_A usa la
integralidad (los "pins"), no sólo la palabra de paridades y el tamaño.
"""
import math, sys
from collections import defaultdict

CLASSES = {
 'mod4_0': (4, [0]), 'mod4_1': (4, [1]), 'mod4_2': (4, [2]), 'mod4_3': (4, [3]),
 'mod8_2': (8, [2]), 'mod8_3': (8, [3]), 'mod8_4': (8, [4]), 'mod8_6': (8, [6]),
 'mod8_1_5': (8, [1, 5]), 'mod8_1_7': (8, [1, 7]),
 'mod16_6': (16, [6]), 'mod16_12': (16, [12]), 'mod16_9_15': (16, [9, 15]), 'mod16_11_15': (16, [11, 15]),
 'mod32_27_28': (32, [27, 28]), 'mod32_1_27_30': (32, [1, 27, 30]), 'mod32_7_25_30': (32, [7, 25, 30]),
 'mod32_7_27_30': (32, [7, 27, 30]), 'mod32_9_27_30': (32, [9, 27, 30]), 'mod32_18_19_31': (32, [18, 19, 31]),
 'mod32_18_23_31': (32, [18, 23, 31]), 'mod32_18_29_31': (32, [18, 29, 31]), 'mod32_19_22_31': (32, [19, 22, 31]),
 'mod32_22_29_31': (32, [22, 29, 31]),
}
def bc13(x8192):  # forced_Bc13: x ≡ 7 (mod 8) o x mod 8192 en {8187, 8178, 8185, 8172, 8182}
    return x8192 % 8 == 7 or x8192 in (8187, 8178, 8185, 8172, 8182)

def cycles(d, mmax=4000, steps=20000):
    found = {}
    for m0 in range(1, mmax):
        m = m0; seen = set()
        for _ in range(steps):
            if m in seen: break
            seen.add(m); m = m // 2 if m % 2 == 0 else 3 * m + d
            if m > 10**12: m = None; break
        if m is None or m not in seen: continue
        cyc = [m]; x = m // 2 if m % 2 == 0 else 3 * m + d
        while x != m: cyc.append(x); x = x // 2 if x % 2 == 0 else 3 * x + d
        mn = min(cyc)
        if math.gcd(mn, d) == 1: found[mn] = cyc
    return found

def check(cyc, d, sign=1):
    res = {}
    for name, (mod, rs) in CLASSES.items():
        inv = pow(d, -1, mod)
        res[name] = any((sign * m * inv) % mod in rs for m in cyc)
    inv = pow(d, -1, 8192)
    res['Bc13'] = any(bc13((sign * m * inv) % 8192) for m in cyc)
    return res

if __name__ == "__main__":
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    avoid = defaultdict(list); total = 0
    # fantasmas negativos de 3x+1: ciclos de -1, -5, -17 (como ciclos de 3x-1 con signo cambiado)
    for name, cyc in [('-1', [1, 2]), ('-5', [5, 14, 7, 20, 10]), ('-17', [17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34])]:
        r = check(cyc, 1, sign=-1)
        print(f"ciclo {name}: evita {[k for k, v in r.items() if not v]}")
    for d in range(1, D, 2):
        if d % 3 == 0: continue
        for mn, cyc in cycles(d).items():
            if d == 1 and mn == 1: continue
            total += 1
            r = check(cyc, d)
            for k, v in r.items():
                if not v: avoid[k].append((d, mn, len(cyc)))
    print(f"ciclos racionales positivos (d < {D}): {total}")
    for k in list(CLASSES) + ['Bc13']:
        ex = avoid.get(k, [])
        print(f"{k:16s} evitada por {len(ex):3d} ciclos", ex[:4])
