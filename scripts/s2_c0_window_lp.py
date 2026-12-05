"""Control C_0 (F2[x]): ¿hay potencial V = lam*L + sum f(ventanas de ancho w) con
par: dV = -lam, impar: dV <= 0 para TODA palabra impar? LP exacto por caminos (potenciales de nodos)."""
import sys, itertools, numpy as np
from scipy.optimize import linprog
w=int(sys.argv[1]); assert w >= 2, "w >= 2 (con w = 1 el estado queda mal armado)"
var={}
def v(k):
    if k not in var: var[k]=len(var)
    return var[k]
rows=[]
def key(win):
    return None if not any(win) else ('f',win)
def add(c,k,x):
    if k is not None: c[k]=c.get(k,0)+x
Z=(0,)*(w-1)
start=('S',)
edges=[]
def rd(st,b):
    hin,hout=st
    prev = hin[-1] if st!=None else 0
    return
# state: (hin w-1, hout w-1, first?) ; o_i = b_i xor b_{i-1}, o_0 = 0 (b_0=1)
first=(Z,Z,True)
seen={first};todo=[first];E=[]
def trans(st,b):
    hin,hout,fst=st
    o = 0 if fst else (b ^ hin[-1])
    c={}
    add(c,key(hin+(b,)),-1); add(c,key(hout+(o,)),1)
    return (hin[1:]+(b,),hout[1:]+(o,),False),c
# first bit must be 1
nst,c=trans(first,1); E.append((start,nst,c,True))
todo=[nst];seen={nst}
while todo:
    s=todo.pop()
    for b in (0,1):
        t,c=trans(s,b); E.append((s,t,c,False))
        if t not in seen: seen.add(t);todo.append(t)
# end: from states with last input bit 1, flush w zeros (input) ; output gets o=b_{L-1}=1 then zeros
for s in list(seen):
    if s[0][-1]!=1: continue
    c={}; st=s
    for j in range(w+1):
        st,cc=trans(st,0)
        for k,x in cc.items(): c[k]=c.get(k,0)+x
    E.append((s,'T',c,False))
for (u,t,c,isstart) in E:
    cc=dict(c)
    if isstart: cc['lam']=cc.get('lam',0)+1
    cc[('pi',u)]=cc.get(('pi',u),0)+1; cc[('pi',t)]=cc.get(('pi',t),0)-1
    rows.append(cc)
rows.append({('pi','T'):1,('pi',start):-1})   # pi(T) - pi(S) <= 0  (longest path <= 0)
for r in rows:
    for k in r: v(k)
n=len(var)
A=np.zeros((len(rows),n))
for i,r in enumerate(rows):
    for k,x in r.items(): A[i,var[k]]=x
bounds=[(None,None)]*n
for k,i in var.items():
    if isinstance(k,tuple) and k[0]=='f': bounds[i]=(0,None)
bounds[var['lam']]=(0,1)
cvec=np.zeros(n);cvec[var['lam']]=-1
res=linprog(cvec,A_ub=A,b_ub=np.zeros(len(rows)),bounds=bounds,method='highs')
print('w',w,'states',len(seen),'status',res.status,'lam*',-res.fun if res.status==0 else None)
if res.status==0 and -res.fun>1e-9:
    x=res.x
    fs={k:x[i] for k,i in var.items() if isinstance(k,tuple) and k[0]=='f' and x[i]>1e-7}
    for k in sorted(fs,key=lambda k:-fs[k])[:12]: print(' ',''.join(map(str,k[1])),round(fs[k],4))
