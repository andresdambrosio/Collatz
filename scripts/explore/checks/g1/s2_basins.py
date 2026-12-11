# g1-s2: densidad de cuencas de ciclos de 3x+d (impares n<=N, gcd(n,d)=1) vs sum_{x in C impar} 1/x
import sys, math
from math import gcd
def run(d,N):
    cyc_of={}; cycles=[]; cnt=[]
    def T(x): 
        x=3*x+d
        while x%2==0: x//=2
        return x
    for n0 in range(1,N+1,2):
        if gcd(n0,d)!=1 or n0 in cyc_of: 
            if n0 in cyc_of: cnt[cyc_of[n0]]+=1
            continue
        path=[]; seen={}; x=n0
        while x not in cyc_of and x not in seen:
            seen[x]=len(path); path.append(x); x=T(x)
            if x>10**30: break
        if x in seen:
            c=path[seen[x]:]; cid=len(cycles); cycles.append(c); cnt.append(0)
            for y in c: cyc_of[y]=cid
        else: cid=cyc_of[x]
        for y in path:
            if y<=4*N: cyc_of[y]=cid
        cnt[cid]+=1
    tot=sum(cnt)
    rows=[]
    for c,k in zip(cycles,cnt):
        h=sum(1/x for x in c); rows.append((min(c),len(c),k/tot,h,(k/tot)/h))
    rows.sort(key=lambda r:-r[2])
    print('d=%d N=%d'%(d,N))
    for r in rows[:8]: print('   min=%d k=%d dens=%.4f sum1/x=%.5f cociente=%.3f'%r)
for d in [5,7,11,13,17,19,23]:
    run(d,2*10**6); sys.stdout.flush()
