# g1-t4: si p | D=2^A-3^k y p > C(A-1,k-1) (cantidad de palabras con k unos, largo A, primer simbolo 1),
# S(w) mod p no puede cubrir F_p. Buscamos tales p con ord_p(2) grande (>= p^(1/2)).
import math
from sympy import factorint, n_order, isprime
from sympy.ntheory import factorint as fi
out=[]
for k in range(5,80):
    A=math.ceil(k*math.log2(3))
    for AA in (A,A+1):
        D=2**AA-3**k
        f=factorint(D, limit=10**6)
        big=max(f)
        if not isprime(big): continue
        W=math.comb(AA,k)  # cota generosa: todas las palabras de largo A con k unos
        if big>W:
            o=n_order(2,big)
            out.append((k,AA,big,W,o,math.log(o)/math.log(big)))
for r in out: print('k=%d A=%d p=%d #palabras<=%d ord_p(2)=%d log_p ord=%.3f'%r)
