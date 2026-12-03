"""Ronda 16 (filtro de ideas, sobreviviente 1): enumeración exacta de bloques paradójicos de Rozier–Terracol por palabra.
Uso: python3 scripts/paradoxical_enum.py KMAX  (ver Ideas/filtro_ideas.md)."""
# Bloques paradójicos = enteros n ≤ x_w en la clase 2-ádica de x_w (x_w punto periódico racional de su palabra w).
import math, sys, time
from fractions import Fraction
KMAX=int(sys.argv[1]) if len(sys.argv)>1 else 22
t0=time.time(); res={}
def rec(k, i, j_left, num, cte, den_pow, r_acc, word_bits, j, out):
    pass
for k in range(2,KMAX+1):
    M=2**k
    for j in range(1,k):
        if 3**j>=M: break
        D=M-3**j; cnt=0; ejemplos=[]
        # enumerar palabras con j unos: S = sum 3^{j-1-i} 2^{p_i}... usar forma: T^k(x) = (3^j x + s)/2^k
        # s se arma recorriendo la palabra: cte' = 3cte+den si impar; den*=2
        stack=[(0,0,0,1,0)]  # (pos, ones, cte, den, word)
        while stack:
            pos,ones,cte,den,w=stack.pop()
            if pos==k:
                # x = cte/D ; residuo de x mod 2^k
                if cte<=D: 
                    # x<=1: solo n=1 posible si r==1
                    pass
                r=(cte*pow(D,-1,M))%M
                n=r if r else M
                while n*D<=cte:
                    if n>2: cnt+=1; 
                    if n>2 and len(ejemplos)<3: ejemplos.append(n)
                    n+=M
                continue
            rem=k-pos
            if ones<j: stack.append((pos+1,ones+1,3*cte+den,den*2,w|(1<<pos)))
            if rem-1>=j-ones: stack.append((pos+1,ones,cte,den*2,w))
        if cnt: res[(j,k)]=(cnt,D,ejemplos)
for (j,k),(c,D,e) in sorted(res.items(),key=lambda t:t[0][1]):
    print(f"j={j:2d} k={k:2d} k/j={k/j:.4f} D=2^k-3^j={D:6d} paradójicos={c} ej={e}")
print(f"{time.time()-t0:.1f}s")
