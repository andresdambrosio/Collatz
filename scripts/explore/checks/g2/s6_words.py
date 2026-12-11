# g2-s6: the "+1" term. Accelerated map: word w of length j with k odd steps -> growth ~ 3^k/2^j.
# N_j = number of words of length j that FIRST reach growth >= x^(B-1) at step j.
# Counting bound: #{m<=x climbing within t0 steps} <= sum_j N_j*(x/2^j + 1).
import math
from fractions import Fraction
def run(K,B,C):
    L=(B-1)*K; t0=int(C*K); l3=math.log2(3)
    alive={0:1}  # k -> number of words not yet reached
    meas=0.0; plus=0
    for j in range(1,t0+1):
        new={}
        for k,c in alive.items():
            for kk in (k,k+1):
                if kk*l3-j>=L:
                    meas+=c*2.0**(-j); plus+=c if j>K else 0
                else: new[kk]=new.get(kk,0)+c
        alive=new
    return meas*2**K, plus
for K in (20,30,40):
    for C in (1.0,1.5,2.0,3.0):
        a,p=run(K,1.3,C)
        print(f"x=2^{K} B=1.3 C={C}: x*P term=2^{math.log2(a):.1f}  '+1' term (words with j>log2 x)=2^{math.log2(p) if p else float('-inf'):.1f}   target x^(2-B)=2^{0.7*K:.1f}")
