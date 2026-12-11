# g1-s3: deriva de kstep para maquinas largas (saltos hacia adelante), calculo rapido de la primera regla
import math, random
from sympy import prime, primerange
def drift(R, M, S=40000, seed=2):
    L=len(M); P=list(primerange(2, prime(R+L+1)+1)); assert len(P)==R+L+1
    st=P[R:]; regs=P[:R]
    rnd=random.Random(seed); tot=0.0; cnt={'pair':0,'frac':0,'final':0,'strip':0,'def':0}
    for _ in range(S):
        n=rnd.randrange(1,10**30)
        D=[i for i,q in enumerate(st) if n%q==0]
        if D and (len(D)>=2 or n%(st[D[0]]**2)==0):
            i=D[0]; j=i if n%(st[i]**2)==0 else D[1]
            tot+=-math.log(st[i]*st[j]); cnt['pair']+=1; continue
        if D:
            i=D[0]
            if i==L: cnt['final']+=1; tot+=-math.log(st[L]); continue
            x=M[i]; cnt['frac']+=1
            if x[0]=='inc': tot+=math.log(regs[x[1]]*st[x[2]]/st[i])
            elif x[0]=='addc': tot+=math.log(regs[x[1]]**x[2]*st[x[3]]/st[i])
            else:
                _,r,j,k=x
                if n%regs[r]==0: tot+=math.log(st[j]/(st[i]*regs[r]))
                else: tot+=math.log(st[k]/st[i])
            continue
        for q in regs:
            if n%q==0: tot+=-math.log(q); cnt['strip']+=1; break
        else:
            tot+=math.log(((n+1)//2)/n); cnt['def']+=1
    return tot/S, {k:v/S for k,v in cnt.items()}
for R,L in [(1,10),(1,100),(2,300),(1,1000),(4,1000)]:
    M=[('inc',(i%R),i+1) for i in range(L-1)]+[('inc',0,0)]
    d,c=drift(R,M); print('inc-chain R=%d L=%d drift=%.4f'%(R,L,d),{k:round(v,3) for k,v in c.items()})
    M=[('decjz',(i%R),i+1,i+1) for i in range(L-1)]+[('inc',0,0)]
    d,c=drift(R,M); print('dec-chain R=%d L=%d drift=%.4f'%(R,L,d),{k:round(v,3) for k,v in c.items()})
