# g1-i2: certificado de Farkas chico (sin familias, n en [2^10,2^14)) para el LP de i2
import numpy as np
from scipy.optimize import linprog
from i2_lp import build, feat
for name,om in [('(3n+1)/2',lambda n:(3*n+1)//2),('3n+1',lambda n:3*n+1)]:
    ns=list(range(2**10,2**14)); A,b=build(ns,om)
    m=len(ns)
    # y>=0, A^T y = 0, sum y = 1, minimizar b^T y (negativo => infactible)
    Aeq=np.vstack([A.T, np.ones((1,m))]); beq=np.concatenate([np.zeros(5),[1]])
    r=linprog(b,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*m,method='highs-ds')
    sup=[(ns[i],round(r.x[i],4)) for i in np.nonzero(r.x>1e-9)[0]]
    print(name,'min b.y=%.4f'%r.fun,'soporte',sup)
