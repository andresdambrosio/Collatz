# g1-t6: b_m(rho) = densidad media de unos binarios de r mod 2^m cuya palabra de paridad (largo m) tiene k unos
import numpy as np
for m in (16,20):
    N=1<<m; r=np.arange(N,dtype=np.int64); x=r.copy(); k=np.zeros(N,dtype=np.int64)
    for _ in range(m):
        b=x&1; k+=b; x=np.where(b==1,(3*x+1)//2,x//2)
    pc=np.zeros(N,dtype=np.int64); y=r.copy()
    for _ in range(m): pc+=y&1; y>>=1
    print('m=%d'%m, ' '.join('rho=%.2f:b=%.3f'%(kk/m,pc[k==kk].mean()/m) for kk in range(0,m+1,max(1,m//8))))
