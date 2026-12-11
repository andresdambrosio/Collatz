import sys,math
Bs=[1.1,1.2,1.3,1.5,1.8,2.0]
for f in sys.argv[1:]:
    rows=[list(map(int,l.split())) for l in open(f)]
    print(f)
    for b,B in enumerate(Bs):
        pts=[(r[0],math.log2(r[1+b])) for r in rows if r[0]>=16 and r[1+b]>0]
        if len(pts)<3: print(f"  B={B}: too few"); continue
        n=len(pts); mx=sum(p[0] for p in pts)/n; my=sum(p[1] for p in pts)/n
        s=sum((p[0]-mx)*(p[1]-my) for p in pts)/sum((p[0]-mx)**2 for p in pts)
        last=[r for r in rows if r[1+b]>0][-1]
        print(f"  B={B}: fit e={s:.3f} (k>=16, n={n}); pred 2-B={2-B:.2f}; at x=2^{last[0]}: log_x count={math.log2(last[1+b])/last[0]:.3f}")
