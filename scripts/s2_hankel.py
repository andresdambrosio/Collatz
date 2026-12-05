"""Rango de Hankel del tiempo de parada total sigma (palabras binarias MSB primero, con 1 inicial).
Si sigma fuera calculable por un autómata con pesos de dimensión D, el rango sería <= D para todo tamaño."""
import itertools, numpy as np, functools
def st_c0(f):
    k=0
    while f!=1: f=(f^(f<<1)^1) if f&1 else f>>1; k+=1
    return k
def st_col(n):
    k=0
    while n!=1: n=(3*n+1)//2 if n&1 else n//2; k+=1
    return k
def words(m): 
    for L in range(m+1):
        for t in itertools.product('01',repeat=L): yield ''.join(t)
def rank(sig,m):
    pre=['1'+u for u in words(m)]; suf=list(words(m))
    H=np.array([[sig(int(u+v,2)) for v in suf] for u in pre],float)
    return np.linalg.matrix_rank(H), H.shape
for name,s in (('C0',st_c0),('Collatz',st_col)):
    for m in range(1,8):
        r,sh=rank(s,m); print(name,m,sh,r,flush=True)
