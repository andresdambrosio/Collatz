"""m-ciclos racionales: para cada patrón (k_i, l_i) el ciclo racional x_i = punto fijo. Restricción de integralidad
débil: 2^{k_i} | x_i + 1 implica x_i >= 2^{k_i} - 1. ¿Qué tan grande puede ser Λ = (K+L) log 2 - K log 3 entre los
patrones que la cumplen? Si max Λ ~ 2^{-αK}, el método 'elemental + Laurent' cierra cuando αK > 11200."""
import sys, math, itertools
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
    best=None
    Lmin=math.ceil(K*L3)-K
    for L in range(Lmin,Lmin+4):
        if 2**(K+L)<=3**K: continue
        for ks in comps(K,m):
            for ls in comps(L,m):
                # compose affine maps x -> (3^k (x+1) - 2^k)/2^(k+l)
                A=Fr(1);B=Fr(0)
                for k,l in zip(ks,ls):
                    a=Fr(3**k,2**(k+l)); b=Fr(3**k-2**k,2**(k+l))
                    A,B=a*A,a*B+b
                x=B/(1-A); ok=True
                for k,l in zip(ks,ls):
                    if x < 2**k-1: ok=False;break
                    x=(3**k*(x+1)-2**k)/2**(k+l)
                if ok:
                    lam=(K+L)*math.log(2)-K*math.log(3)
                    if best is None or lam>best[0]: best=(lam,ks,ls)
    if best: print(K, f"maxΛ={best[0]:.3e}", f"-log2(maxΛ)/K={-math.log2(best[0])/K:.3f}", best[1],best[2],flush=True)
    else: print(K,'ninguno')
