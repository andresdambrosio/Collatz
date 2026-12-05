"""LP muestreado (cota inferior de infactibilidad): V(n) = len_b(n) + sum f(ventanas de ancho w, base b, relleno con ceros),
f >= 0. Pide V(F(n)) - V(n) <= -eps para n de las muestras con len >= L0. Si el LP muestreado da eps <= 0,
NO existe certificado de la clase (la infactibilidad en un subconjunto vale en general)."""
import sys, random, numpy as np
from scipy.sparse import lil_matrix
from scipy.optimize import linprog
def farkas(n):
    if n%3==1: return (n-1)//3
    if n%6 in (0,2): return n//2
    return (3*n+1)//2
def col(n): return (3*n+1)//2 if n&1 else n//2
def c0(f): return (f^(f<<1)^1) if f&1 else f>>1
MAPS={'farkas':farkas,'collatz':col,'c0':c0}
def digits(n,b):
    d=[]
    while n: d.append(n%b); n//=b
    return d
def wins(n,b,w):
    d=[0]*(w-1)+digits(n,b)+[0]*(w-1)
    out={}
    for i in range(len(d)-w+1):
        t=tuple(d[i:i+w])
        if any(t): out[t]=out.get(t,0)+1
    return out, len(digits(n,b))
def run(name,b,w,L0,N,seed=1):
    F=MAPS[name]; rnd=random.Random(seed)
    lo=b**(L0-1)
    S=set(range(lo,min(lo*b**3,lo+200000)))
    for _ in range(N):
        L=rnd.randrange(L0,L0+25); n=rnd.randrange(b**(L-1),b**L)
        S.add(n)
        # sparse / structured
        S.add(b**L+rnd.randrange(1,b**3)); S.add(b**L-1-rnd.randrange(0,b))
    var={'eps':0}; rows=[];rhs=[]
    for n in S:
        m=F(n)
        a,la=wins(n,b,w); c,lc=wins(m,b,w)
        coef={}
        for k,x in c.items(): coef[k]=coef.get(k,0)+x
        for k,x in a.items(): coef[k]=coef.get(k,0)-x
        coef['eps']=1
        for k in coef: var.setdefault(k,len(var))
        rows.append(coef); rhs.append(la-lc)
    A=lil_matrix((len(rows),len(var)))
    for i,r in enumerate(rows):
        for k,x in r.items():
            if x: A[i,var[k]]=x
    c=np.zeros(len(var)); c[0]=-1
    bnd=[(0,100)]*len(var); bnd[0]=(None,1)
    res=linprog(c,A_ub=A.tocsr(),b_ub=np.array(rhs,float),bounds=bnd,method='highs')
    print(f'{name:8s} base {b} w {w} L0 {L0} muestras {len(S)} vars {len(var)}: eps* =',
          round(-res.fun,5) if res.status==0 else res.message, flush=True)
for (name,b) in [('c0',2),('farkas',2),('farkas',6),('collatz',2),('collatz',6)]:
    for w in (2,3,4,5):
        run(name,b,w,L0=8 if b==2 else 4,N=20000)
