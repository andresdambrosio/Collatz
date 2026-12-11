# g1-t3: para palabras sturmianas de pendiente rho e intercepto x, ¿hay tiempos t con una sombra
# de periodo p (denominador de convergente) tan larga que viola g1-t1?  score = r(t,p)-p ... 
# condicion de violacion de t1 en tiempo t: q >= log2(n_t+1) + 0.585 k, con log2(n_t+1) <= log2(n0+1) + g*t + O(1),
# g = rho*log2(3)-1. Medimos M(p) = max_t [ q(t,p) - 0.585*k(t,p) - g*t ]; t3 necesita M(p) -> +inf.
import numpy as np, math, random
c=math.log2(3)-1
def conv_dens(r, N=40):
    a=[];x=r
    hs=[0,1]; qs=[1,0]
    out=[]
    for _ in range(N):
        ai=int(math.floor(x)); qn=ai*qs[-1]+qs[-2]; qs.append(qn); out.append(qn)
        fr=x-ai
        if fr<1e-12: break
        x=1/fr
    return [q for q in out if q>0]
def run(rho,x,Tlen=400000):
    t=np.arange(Tlen+1,dtype=np.float64)
    s=np.floor(t*rho+x)
    w=(s[1:]-s[:-1]).astype(np.int8)
    g=rho*math.log2(3)-1
    cs=np.concatenate([[0],np.cumsum(w)])
    res=[]
    for p in conv_dens(rho):
        if p<5 or 3*p>Tlen//4: continue
        a=(w[:-p]==w[p:])
        n=len(a); r=np.zeros(n+1,dtype=np.int64)
        # run length of agreement starting at i
        idx=np.where(~a)[0]
        if len(idx)==0: continue
        nxt=np.full(n,n); 
        # next mismatch index >= i
        pos=np.searchsorted(idx,np.arange(n))
        nxt=np.where(pos<len(idx), idx[np.minimum(pos,len(idx)-1)], n)
        q=nxt-np.arange(n)          # w[i..i+p+q) es p-periodico, q = largo extra
        T=min(n, Tlen-p)
        k=(cs[p:p+T]-cs[:T])
        score=q[:T]-c*k-g*np.arange(T)
        j=int(np.argmax(score)); res.append((p,round(float(score[j]),1),j))
    return res
rnd=random.Random(5)
for rho in [math.log(2,3), (math.sqrt(5)-1)/2+0.02, math.sqrt(2)-0.7, math.sqrt(3)-1, (math.sqrt(5)+3)/6, math.sqrt(0.8), (math.sqrt(5)+5)/8, math.sqrt(0.97)]:
    for x in [0.0]+[rnd.random() for _ in range(3)]:
        print('rho=%.4f x=%.3f'%(rho,x), run(rho,x)[-5:])
