# g1-t1: verifica q < log2(n+1) + (log2 3 - 1) k para todo n < 2^B, todo p <= PMAX, tiempo t=0 y
# tambien en cada tiempo t de la orbita (n_t en lugar de n) hasta TMAX.
import math, sys
B=int(sys.argv[1]) if len(sys.argv)>1 else 20
PMAX=24; W=160; c=math.log2(3)-1
def word(n,W):
    w=[]
    for _ in range(W):
        b=n&1; w.append(b); n=(3*n+1)//2 if b else n//2
    return w
def excluded(V):
    p=len(V)
    if all(x==0 for x in V): return True
    if p%2==0 and all(V[i]!=V[i+1] for i in range(p-1)) and V[0]!=V[-1]: return True  # rotacion de (10)^j
    return False
worst=-1e9; arg=None; viol=[]
for n in range(1,1<<B):
    w=word(n,W)
    for p in range(1,PMAX+1):
        q=0
        while p+q<W and w[p+q]==w[q]: q+=1
        if p+q>=W: 
            if excluded(w[:p]): continue
            viol.append((n,p,'saturado')); continue
        V=w[:p]
        if excluded(V): continue
        k=sum(V); slack=q-(math.log2(n+1)+c*k)
        if slack>worst: worst=slack; arg=(n,p,q,k)
        if slack>=0: viol.append((n,p,q,k))
print('B=',B,'violaciones:',len(viol),viol[:10]); print('peor holgura q-bound=%.4f en (n,p,q,k)='%worst,arg)
