import numpy as np
from scipy.optimize import linprog
def F(f): return (f^(f<<1)^1) if f&1 else f>>1
def runs(f):
    r=0;p=0
    while f: b=f&1; r+= (b and not p); p=b; f>>=1
    return r
def tz(f):
    if f==0: return 0
    return (f&-f).bit_length()-1
def topgap(f):  # deg - deg of second highest 1
    d=f.bit_length()-1; g=f^(1<<d)
    return d-(g.bit_length()-1) if g else d+1
def feats(f):
    d=f.bit_length()-1
    return [d, bin(f).count('1'), runs(f), tz(f^1), topgap(f), tz(f>>1 ^ 0) if f>1 else 0]
names=['deg','pop','runs','tz(f+1)','topgap','tz(f>>1)']
X=[];
for f in range(2,1<<15):
    a=np.array(feats(f));b=np.array(feats(F(f)))
    X.append(b-a)
X=np.array(X,float)
# find c with X c <= -1, c free, minimize sum|c| ; just feasibility
k=len(names)
res=linprog(np.zeros(k),A_ub=X,b_ub=-np.ones(len(X)),bounds=[(-50,50)]*k,method='highs')
print(res.status, dict(zip(names,np.round(res.x,3))) if res.status==0 else res.message)
for sub in [[0,1],[0,2],[0,3],[0,1,2],[0,1,2,3],[0,4],[0,2,4],[0,1,2,3,4]]:
    r=linprog(np.zeros(len(sub)),A_ub=X[:,sub],b_ub=-np.ones(len(X)),bounds=[(-50,50)]*len(sub),method='highs')
    print([names[i] for i in sub], r.status, np.round(r.x,3) if r.status==0 else '')
