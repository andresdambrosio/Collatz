# g1-i6: L_i(m)=3^i 2^(K-i) m - 1; comprobar L_{i+1} = (3 L_i + 1)/2 (= T^2 clasico) y pares de primos
# en la misma cadena con m = 0 mod M (p = q = -1 mod M); admisibilidad (m=0 da -1 en todo primo).
from sympy import isprime
K=12; M=30
ok=all((3*(3**i*2**(K-i)*m-1)+1)//2 == 3**(i+1)*2**(K-i-1)*m-1 for m in range(1,200) for i in range(K-1))
print('L_{i+1}=T_acel(L_i):',ok)
cnt=0; ex=[]
for t in range(1,3000):
    m=M*t
    ps=[i for i in range(K) if isprime(3**i*2**(K-i)*m-1)]
    if len(ps)>=2:
        cnt+=1
        if len(ex)<3: ex.append((m,ps,[3**i*2**(K-i)*m-1 for i in ps[:2]]))
print('K=%d M=%d: m=M*t, t<3000 con >=2 primos en la cadena: %d'%(K,M,cnt), ex)
