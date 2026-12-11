# g1-s3: deriva logaritmica media (Haar ~ muestreo uniforme) de kstep (Collatz/Conway/Affine.lean)
import math, random
from sympy import prime
def pr(k): return prime(k+1)
def block(R,i,x):
    t=x[0]
    if t=='inc': _,r,j=x; return [(pr(r)*pr(R+j), pr(R+i))]
    if t=='decjz': _,r,j,k=x; return [(pr(R+j), pr(R+i)*pr(r)), (pr(R+k), pr(R+i))]
    if t=='addc': _,r,k,j=x; return [(pr(r)**k*pr(R+j), pr(R+i))]
def rules(R,M):
    L=len(M)
    pairs=[(1,pr(R+i)*pr(R+j)) for i in range(L+1) for j in range(L+1)]
    fr=[]
    for i,x in enumerate(M): fr+=block(R,i,x)
    return pairs+fr+[(1,pr(R+L))]+[(1,pr(r)) for r in range(R)]
def kstep(rl,n):
    for a,b in rl:
        if n%b==0: return a*(n//b)
    return (n+1)//2
def drift(R,M,S=200000,seed=1):
    rl=rules(R,M); rnd=random.Random(seed); s=0.0
    for _ in range(S):
        n=rnd.randrange(1,10**15); s+=math.log(kstep(rl,n)/n)
    return s/S
machines={
 'loop_inc':(1,[('inc',0,0)]),
 'count_up_2regs':(2,[('inc',0,1),('inc',1,0)]),
 'transfer':(2,[('decjz',0,1,2),('inc',1,0)]),
 'addc_big':(1,[('addc',0,20,0)]),
 'addc_fwd':(2,[('addc',0,5,1),('addc',1,5,2),('inc',0,0)]),
}
for k,(R,M) in machines.items():
    print(k, 'R=',R,'drift=%.4f'%drift(R,M))
