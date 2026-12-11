# g1-t5: T(n)=ceil(2^(j/k) n) si n impar, n/2 si par. ¿Todas las orbitas n<=N caen en ciclos? ciclos y excursiones.
import sys, gmpy2
from gmpy2 import mpz, iroot
def ceilbeta(n,j,k):
    X=mpz(2)**j*mpz(n)**k
    r,exact=iroot(X,k)
    return int(r) if exact else int(r)+1
def study(j,k,N,cap_bits=4000,maxsteps=10**6):
    status={}  # n -> cycle id
    cycles=[]; maxexc=(0,0); worst_steps=(0,0)
    for n0 in range(1,N+1):
        if n0 in status: continue
        path=[]; pos={}; n=n0; steps=0
        while n not in status and n not in pos:
            pos[n]=len(path); path.append(n)
            n = n//2 if n%2==0 else ceilbeta(n,j,k)
            steps+=1
            if n.bit_length()>cap_bits or steps>maxsteps:
                print('  ESCAPA? n0=',n0,'bits',n.bit_length(),'pasos',steps); return
        if n in pos:
            cyc=path[pos[n]:]; cid=len(cycles); cycles.append((min(cyc),len(cyc),max(cyc)))
            for m in path: status[m]=cid
        else:
            cid=status[n]
            for m in path: status[m]=cid
        mx=max(path)
        if mx/n0>maxexc[0]: maxexc=(mx/n0,n0)
        if steps>worst_steps[0]: worst_steps=(steps,n0)
    print('j/k=%d/%d N=%d ciclos=%d'%(j,k,N,len(cycles)),'(min,largo,max) primeros:',sorted(cycles)[:8])
    print('   max excursion/n0=%.1f en n0=%d; max pasos nuevos=%d en n0=%d'%(maxexc[0],maxexc[1],worst_steps[0],worst_steps[1]))
for j,k,N in [(1,2,10**5),(3,5,10**5),(7,12,10**5),(24,41,10**5),(65,111,3*10**4)]:
    study(j,k,N); sys.stdout.flush()
