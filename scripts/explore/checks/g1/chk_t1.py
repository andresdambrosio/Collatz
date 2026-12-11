import math, itertools
def par(n, L):
    s=[]
    for _ in range(L):
        b=n&1; s.append(b); n = (3*n+1)//2 if b else n//2
    return s
L=80; worst=-1e9; viol=0
for n in range(1, 1<<15):
    s=par(n,L)
    for p in range(1,13):
        V=s[:p]
        if all(V[i]==(1-i%2) for i in range(p)) and p%2==0: continue  # power of '10'
        if all(v==0 for v in V): continue
        q=0
        while p+q<L and s[p+q]==V[q%p]: q+=1
        if p+q>=L: continue
        k=sum(V); bound=math.log2(n+1)+(math.log2(3)-1)*k
        worst=max(worst,q-bound)
        if q>=bound: viol+=1
print("violaciones",viol,"max q-bound",round(worst,3))
