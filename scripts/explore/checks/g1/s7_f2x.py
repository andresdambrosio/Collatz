# g1-s7: T_g(f) = f/x si x|f, si no g*f+1 sobre F2[x] (bits = coeficientes, bit0 = termino constante)
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def study(g,D,cap=200,steps=20000):
    cyc=set(); grow=0; att={}
    for f0 in range(1,1<<(D+1)):
        f=f0; seen={}; t=0
        while f not in seen and f.bit_length()<=cap and t<steps:
            if f in att: break
            seen[f]=t; t+=1
            f = f>>1 if f&1==0 else mul(g,f)^1
        if f in att: res=att[f]
        elif f in seen:
            # ciclo: representante minimo
            c=[f]; y=(f>>1 if f&1==0 else mul(g,f)^1)
            while y!=f: c.append(y); y=(y>>1 if y&1==0 else mul(g,y)^1)
            res=min(c); cyc.add((res,len(c)))
        else: res='grow'; grow+=1
        for y in seen: att[y]=res
    return cyc,grow
for name,g in [('x+1',0b11),('x^2+1',0b101),('x^2+x+1',0b111),('x^3+x+1',0b1011),('x^3+x^2+1',0b1101)]:
    cyc,grow=study(g,14)
    print(name,'ciclos (min,largo):',sorted(cyc)[:6],'... total',len(cyc),'| f con grado>200:',grow)
