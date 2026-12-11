# g1-i2: LP de pesos para Phi(n)=a log n + b s2(n) + c s3(n) + d v2(n+1) + e v3(n)
# restricciones: impar n>=N: Phi(T n) <= Phi(n) - 1 ; par n>=N: Phi(n/2) <= Phi(n) (no estricta: lo mas debil posible)
import math, sys
import numpy as np
from scipy.optimize import linprog
def s(n,b):
    t=0
    while n: t+=n%b; n//=b
    return t
def v(n,p):
    t=0
    while n%p==0: n//=p; t+=1
    return t
def feat(n): return np.array([math.log(n), s(n,2), s(n,3), v(n+1,2), v(n,3)],dtype=float)
def build(ns, odd_map):
    A=[];bb=[]
    for n in ns:
        if n%2: A.append(feat(odd_map(n))-feat(n)); bb.append(-1.0)
        else: A.append(feat(n//2)-feat(n)); bb.append(0.0)
    return np.array(A),np.array(bb)
if __name__=="__main__":
  for name,om in [('(3n+1)/2',lambda n:(3*n+1)//2),('3n+1',lambda n:3*n+1)]:
      for lo,hi in [(2**10,2**14),(2**12,2**17)]:
          ns=list(range(lo,hi))
          # familias adversarias
          for K in range(20,200,7):
              for m in (1,3,5,7,9,11):
                  x=2**K*m-1; ns+= [x, (3*x+1)//2, 3**K*m-1, 2*(3**K*m-1)]
          A,b=build(ns,om)
          r=linprog(np.zeros(5),A_ub=A,b_ub=b,bounds=[(None,None)]*5,method='highs')
          print(name,'n en [%d,%d)'%(lo,hi),'+familias:', 'FACTIBLE w=%s'%np.round(r.x,4) if r.status==0 else 'INFACTIBLE (status %d)'%r.status)
