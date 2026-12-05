"""Lema G3: exponente asintótico alpha_m del método "integralidad + identidad exacta" para m-ciclos.
alpha_m = min sobre formas de ciclo de max_i (k_i - max_s U_{i,s})/K, con u_j = log2(3^{k_j}/2^{k_j+l_j}) <= c k_j y sum u <= 0.
Uso: python3 scripts/g3_lp.py M   (imprime alpha_m para m = 2..M; c = 0,585 y 0,6). Ver Collatz/ThreeCycle.lean."""
import itertools, math, sys
import numpy as np
from scipy.optimize import linprog
c=math.log2(3)-1
def alpha(m):
    best=(9,None)
    # vars: k_0..k_{m-1}, l_0..l_{m-1}, t
    n=2*m+1
    for br in itertools.product(range(m),repeat=m):
        A=[];b=[]
        for i in range(m):
            row=np.zeros(n); row[i]+=1; row[-1]=-1
            for t in range(1,br[i]+1):
                j=(i-t)%m; row[j]-=c; row[m+j]+=1   # -u_j = -c k_j + l_j
            A.append(row); b.append(0)
        Aeq=[np.r_[np.ones(m),np.zeros(m),0], np.r_[c*np.ones(m),-np.ones(m),0]]
        res=linprog(np.r_[np.zeros(2*m),1],A_ub=A,b_ub=b,A_eq=Aeq,b_eq=[1,0],bounds=[(0,None)]*(2*m)+[(None,None)])
        if res.status==0 and res.fun<best[0]-1e-12: best=(res.fun,br,res.x)
    return best
for m in range(2,int(sys.argv[1])+1):
    a,br,x=alpha(m)
    print(m, round(a,5), br, np.round(x[:m],4), np.round(x[m:2*m],4), flush=True)
