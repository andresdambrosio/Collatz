"""C_k rápido con operaciones de bits (ronda 13). Mismo mapa que scripts/carry_trunc.py.

Acarreo que entra a la posición i con edad j: Cin_1 = (G << 1) | cin, Cin_{j+1} = (P & Cin_j) << 1 (j < k),
con G = a & b (nace con edad 1) y P = a ^ b (propaga). Los de edad > k se descartan.
"""
import sys, random
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from carry_trunc import add_trunc

def add_fast(a, b, k, cin=1):
    if k is None: return a + b + cin
    if k == 0: return a ^ b ^ cin
    G, P = a & b, a ^ b
    c = (G << 1) | cin
    tot = c
    for _ in range(k - 1):
        c = (P & c) << 1
        tot |= c
    return P ^ tot

def step(n, k=3):
    return n >> 1 if n % 2 == 0 else add_fast(n, n << 1, k) >> 1

if __name__ == "__main__":
    rnd = random.Random(1)
    for k in [0, 1, 2, 3, 4, 6]:
        for _ in range(20000):
            n = rnd.getrandbits(rnd.randint(1, 200)) | 1
            assert add_fast(n, 2 * n, k) == add_trunc(n, 2 * n, k), (k, n)
    print("ok: add_fast == add_trunc")
