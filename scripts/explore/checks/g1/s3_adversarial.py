# g1-s3: maquina adversaria: todo estado salta al ultimo estado (incluido el de parada L-1 -> L) con inc
from s3_kstep_drift_big import drift
for R,L in [(1,50),(1,300),(1,1500),(3,1500)]:
    M=[('inc',0,L-1) for i in range(L-1)]+[('inc',0,0)]
    d,c=drift(R,M,S=30000); print('jump-to-end R=%d L=%d drift=%.4f'%(R,L,d),{k:round(v,3) for k,v in c.items()})
    M=[('inc',0,L) for i in range(L)]
    d,c=drift(R,M,S=30000); print('jump-to-halt R=%d L=%d drift=%.4f'%(R,L,d))
