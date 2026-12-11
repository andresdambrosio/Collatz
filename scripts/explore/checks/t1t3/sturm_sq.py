"""Para palabras sturmianas x_i = floor((i+1)ρ+θ) − floor(iρ+θ): margen M(s) = p_s − 2.41·c(ρ)·s, con p_s el período
más largo de un cuadrado que empieza en s y c(ρ) = ρ·log2(3) − 1 (crecimiento por paso de log2 de una órbita con esa
pendiente). Por no_long_square, una órbita con esa palabra necesita 2.41·log2(n+1) ≥ M(s) para todo s (aprox.)."""
import numpy as np, math, sys
L43 = 1/math.log2(4/3)
def word(rho, th, S):
    i = np.arange(S+1, dtype=np.float64)
    f = np.floor(i*rho+th)
    return (f[1:]-f[:-1]).astype(np.int8)
def margin(rho, th, S=12000, P=3000):
    x = word(rho, th, S+2*P)
    c = rho*math.log2(3)-1
    best = np.zeros(S, dtype=np.int64)
    for p in range(1, P+1):
        e = (x[:-p] == x[p:])
        # run[i] = largo de la corrida de True desde i
        run = np.zeros(len(e)+1, dtype=np.int64)
        for_i = e[::-1].astype(np.int64)
        # corrida acumulada desde el final
        r = np.zeros(len(e), dtype=np.int64); acc = 0
        idx = np.where(~e)[0]
        # distancia al próximo False
        nxt = np.full(len(e)+1, len(e)); nxt[idx] = idx
        nxt = np.minimum.accumulate(nxt[::-1])[::-1][:len(e)]
        runlen = nxt - np.arange(len(e))
        ok = runlen[:S] >= p
        best[ok] = p
    s = np.arange(S)
    M = best - L43*c*s
    j = int(np.argmax(M))
    return M.max(), j, best[j]
if __name__ == "__main__":
  for rho in [0.64, 0.7, (math.sqrt(5)-1)/2+0.0, 0.75, 0.8, 0.9, math.log(3,2)-1+0.4, 0.97]:
      out=[]
    for th in [0.0, rho, 0.123, 0.5, 0.777]:
        M, s, p = margin(rho, th)
        out.append(f"θ={th:.3f}: M={M:7.1f} (s={s}, p={p})")
    print(f"ρ={rho:.4f} c·2.41={L43*(rho*math.log2(3)-1):.3f} |", " ; ".join(out), flush=True)
