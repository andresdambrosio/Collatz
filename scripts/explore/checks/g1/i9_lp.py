# g1-i9: LP para Phi(n)=a log n + b log core6(n+1) + c v2(n+1) + d v3(n+1) + e log rad(n), paso tramo-a-tramo
# sobre impares: S(n) = parte impar de 3^r (n+1)/2^r - 1, r = v2(n+1). Restriccion Phi(S n) <= Phi(n) - 1.
import math, numpy as np
from scipy.optimize import linprog
from sympy import primefactors
def v(n,p):
    t=0
    while n%p==0: n//=p; t+=1
    return t
def core6(n):
    while n%2==0: n//=2
    while n%3==0: n//=3
    return n
def rad(n):
    r=1
    for p in primefactors(n): r*=p
    return r
def feat(n): return np.array([math.log(n), math.log(core6(n+1)), v(n+1,2), v(n+1,3), math.log(rad(n))])
def S(n):
    r=v(n+1,2); x=3**r*((n+1)>>r)-1
    while x%2==0: x//=2
    return x
def lp(ns):
    A=np.array([feat(S(n))-feat(n) for n in ns]); b=-np.ones(len(ns))
    r=linprog(np.zeros(5),A_ub=A,b_ub=b,bounds=[(None,None)]*5,method='highs')
    return r
for lo,hi in [(2**10,2**14),(2**14,2**17)]:
    ns=[n for n in range(lo,hi) if n%2]
    r=lp(ns); print('impares en [%d,%d):'%(lo,hi),'FACTIBLE %s'%np.round(r.x,3) if r.status==0 else 'INFACTIBLE')
# certificado chico
ns=[n for n in range(2**10,2**14) if n%2]
A=np.array([feat(S(n))-feat(n) for n in ns]); m=len(ns)
Aeq=np.vstack([A.T,np.ones((1,m))]); beq=np.concatenate([np.zeros(5),[1]])
r=linprog(-np.ones(m),A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*m,method='highs-ds')
print('Farkas: b.y=%.3f soporte'%r.fun,[(ns[i],round(r.x[i],3),S(ns[i])) for i in np.nonzero(r.x>1e-9)[0]])
