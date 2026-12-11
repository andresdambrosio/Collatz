import math
def parw(n, L):
    w=[]
    for _ in range(L):
        w.append(n&1); n = (3*n+1)//2 if n&1 else n//2
    return w
best=[]
N=1<<18
for n in range(1,N):
    B=math.log(n+1)/math.log(4/3)
    P=int(B)+3
    w=parw(n,2*P+2)
    for p in range(P,0,-1):
        if w[:p]==w[p:2*p]:
            # excluir n periódico con período p
            m=n
            for _ in range(p): m=(3*m+1)//2 if m&1 else m//2
            if m!=n:
                best.append((p/B,p,n)); 
            break
best.sort(reverse=True)
print("cociente p / (log(n+1)/log(4/3)) más alto:", [(round(r,3),p,n) for r,p,n in best[:5]])
print("cuántos n < 2^18 empiezan con un cuadrado de período ≥ log2(n+1):",
      sum(1 for r,p,n in best if p >= math.log2(n+1)))
