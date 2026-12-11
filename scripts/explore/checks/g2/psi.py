import numpy as np, math
X=2**25; c=np.fromfile('cnt_25_22.bin',dtype=np.uint32)
def psi(n): return n*int(c[n])/X
# typical Psi over n in [2^9,2^12], n%3!=0
ns=[n for n in range(2**9,2**12) if n%3]
ps=np.array([psi(n) for n in ns]); print("Psi n in[2^9,2^12), n!=0 mod3: median %.3f  min %.4f max %.1f"%(np.median(ps),ps.min(),ps.max()))
print("argmax:", ns[int(ps.argmax())], " argmin:", ns[int(ps.argmin())])
for k in (7,9,11,13):
    n=2**k-1; print(f"n=2^{k}-1={n}: Psi={psi(n):.3f}")
    # along orbit: classical points 3^j 2^{k-j}-1 after j odd steps (in classical map: 2^k-1 -> 3*2^k-2 -> 3*2^{k-1}-1 ...)
    v=n; best=(0,n)
    while v!=1:
        if v<=2**22 and v>n and v%3:
            best=max(best,(psi(v)/psi(n), v))
        v=3*v+1 if v&1 else v//2
    print(f"   max over orbit points v<=2^22 of Psi(v)/Psi(n) = {best[0]:.1f} at v={best[1]} (v/n={best[1]/n:.1f})")
for v in (27,9232,7288,3077):
    print(v, "Psi=%.3f"%psi(v), "X/v=%.0f"%(X/v))
