# Fuerza bruta del lema G3: peor caso exacto de min_i f_i sobre patrones de m rachas (python3 scripts/g3_brute.py 3 45).
# G(K) = max over 3-run patterns (k_i,l_i >= 1, 2^{K+L} > 3^K, E <= 3) of min_i f_i,
# f_i = 2^{-k_i} * sum_{s=0}^{m-1} prod_{t=1}^{s} r_{i-t},  r_j = 3^{k_j}/2^{k_j+l_j}
import math, sys
from fractions import Fraction as Fr
m=int(sys.argv[1]); Kmax=int(sys.argv[2])
def comps(n,parts):
    if parts==1:
        if n>=1: yield (n,)
        return
    for a in range(1,n-parts+2):
        for r in comps(n-a,parts-1): yield (a,)+r
L3=math.log2(3)
for K in range(m,Kmax+1):
    G=0;arg=None
    Lmin=math.floor(K*L3)-K+1
    for L in range(Lmin,Lmin+3):
        for ks in comps(K,m):
            for ls in comps(L,m):
                lr=[k*L3-k-l for k,l in zip(ks,ls)]   # log2 r
                fm=min(-ks[i]+math.log2(sum(2**sum(lr[(i-t)%m] for t in range(1,s+1)) for s in range(m))) for i in range(m))
                if fm>G or arg is None: G=fm;arg=(ks,ls)
    print(K, f"log2 G={G:.2f}", f"-log2G/K={-G/K:.3f}", arg, flush=True)
