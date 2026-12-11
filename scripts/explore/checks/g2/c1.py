# g2-c1: for n<2^14 with word w (accelerated), every prefix U V^e (|U|=u,|V|=p, u+p<=40) with n_u not periodic:
# L=|UV^e| <= u+p+log2(3/2)(kU+kV)+log2(n+1). Report max slack ratio.
import math
l=math.log2(1.5)
def orbit(n,L):
    xs=[n];w=[]
    for _ in range(L):
        x=xs[-1]; w.append(x&1); xs.append((3*x+1)//2 if x&1 else x//2)
    return w,xs
viol=0;best=(0,None)
for n in range(1,2**14):
    w,xs=orbit(n,400)
    for u in range(0,30):
        for p in range(1,30):
            # skip if n_u is a periodic point with period p (T^p n_u == n_u)
            if xs[u+p]==xs[u]: continue
            Lr=p
            while u+Lr<len(w) and w[u+Lr]==w[u+Lr-p]: Lr+=1
            L=u+Lr
            if u+Lr>=len(w): continue
            kU=sum(w[:u]); kV=sum(w[u:u+p])
            bound=u+p+l*(kU+kV)+math.log2(n+1)
            if L>bound+1e-9: viol+=1; print("VIOL",n,u,p,L,bound)
            r=L-(u+p+l*(kU+kV)); 
            if r/math.log2(n+1)>best[0]: best=(r/math.log2(n+1),(n,u,p,L))
print("violations",viol,"max (L-u-p-l(kU+kV))/log2(n+1)",best)
