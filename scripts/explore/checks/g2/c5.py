# g2-c5: sigma(n) vs A_P(n) = max_{p<=P} (initial run with period p) - p, accelerated map.
import random
def word(n,L):
    w=[];x=n
    for _ in range(L):
        w.append(x&1); x=(3*x+1)//2 if x&1 else x//2
    return w
def sigma(n):
    x=n;j=0
    while True:
        x=(3*x+1)//2 if x&1 else x//2; j+=1
        if x<n: return j
def AP(n,P=12):
    w=word(n,600); best=0
    for p in range(1,P+1):
        l=p
        while l<len(w) and w[l]==w[l-p]: l+=1
        best=max(best,l-p)
    return best
recs=[27,703,10087,35655,270271,362343,381727,626331,1027431,1126015,8088063,13421671,20638335,26716671,56924955,63728127]
for n in recs: print(n,"sigma",sigma(n),"A12",AP(n))
random.seed(1)
# among random n<2^40 with sigma>=150: A12 distribution
cnt=0;mx=0;out=[]
while cnt<20:
    n=random.randrange(3,2**40,2)
    s=sigma(n)
    if s>=120: cnt+=1; out.append((s,AP(n)))
print("random n<2^40 with sigma>=120: (sigma,A12):",out)
