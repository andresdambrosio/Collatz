"""Ronda 13: búsqueda local (ascenso con reinicios) de la vida máxima de C_k para números de L cifras."""
import sys, random
from c3_fast import step

def life(n, k, cap=100000):
    t = 0
    while n > 2 and t < cap:
        n = step(n, k); t += 1
    return t

def climb(L, k, iters, rnd):
    best = (1 << (L - 1)) | rnd.getrandbits(L - 1) | 1; bl = life(best, k)
    cur, cl = best, bl
    for i in range(iters):
        m = cur
        for _ in range(rnd.choice([1, 1, 2, 3])):
            m ^= 1 << rnd.randrange(L - 1)
        m |= 1
        ml = life(m, k)
        if ml >= cl:
            cur, cl = m, ml
            if ml > bl: best, bl = m, ml
        if i % 4000 == 3999:  # reinicio desde el mejor con perturbación
            cur = best ^ rnd.getrandbits(L - 1) & rnd.getrandbits(L - 1) & rnd.getrandbits(L - 1); cur |= 1 | (1 << (L - 1)); cl = life(cur, k)
    return bl, best

if __name__ == "__main__":
    k = int(sys.argv[1]); iters = int(sys.argv[2])
    rnd = random.Random(7)
    for L in [int(x) for x in sys.argv[3].split(',')]:
        bl, b = climb(L, k, iters, rnd)
        print(f"k={k} L={L:4d} vida>={bl:6d} ({bl/L:.2f} L)", flush=True)
