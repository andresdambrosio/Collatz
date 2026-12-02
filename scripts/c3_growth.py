"""Ronda 13: crecimiento máximo G(t) del triplicado truncado g(x) = x + 2x (acarreos de vida <= k), t pasos.

g se calcula con un transductor que lee x de abajo hacia arriba con estado (bit anterior, edad del acarreo).
t pasos = t transductores en cascada. Recorremos todos los estados alcanzables de la cascada (sobre TODAS las
tiras x), y al leer el bit de arriba de x (que es 1) vaciamos con ceros y medimos
  crecimiento = (posición del 1 más alto de g^t(x)) − (posición del 1 más alto de x).
G(t) = máximo sobre x. Si G(t0) < t0 para algún t0, C_k no tiene órbitas divergentes (ver Ideas/acarreos.md, ronda 13).
"""
import sys

def layer(state, a, k):
    p, c = state
    b = p
    s = a + b + (1 if c else 0)
    out = s & 1
    if a & b: nc = 1
    elif (a ^ b) and c: nc = c + 1 if c + 1 <= k else 0
    else: nc = 0
    return (a, nc), out

def cascade(states, a, k):
    new = []
    for st in states:
        st2, a = layer(st, a, k)
        new.append(st2)
    return tuple(new), a

def flush(states, k, t):
    """Lee ceros hasta vaciar; devuelve el offset del último 1 de salida (0 si no hay)."""
    last = 0
    st = states
    for f in range(1, t * (k + 3) + 6):
        st, o = cascade(st, 0, k)
        if o: last = f
    return last

def G(t, k, D=None):
    D = D or 4 * t + 8
    start = (tuple((0, 0) for _ in range(t)), D)  # d = distancia desde el último 1 de salida (tope D)
    seen = {start}; frontier = [start]
    best = None; arg = None
    while frontier:
        nf = []
        for st, d in frontier:
            for a in (0, 1):
                st2, o = cascade(st, a, k)
                d2 = 0 if o else min(d + 1, D)
                if a == 1:
                    f = flush(st2, k, t)
                    gr = f if f > 0 else -d2
                    if best is None or gr > best: best, arg = gr, (st2, d2)
                key = (st2, d2)
                if key not in seen:
                    seen.add(key); nf.append(key)
        frontier = nf
    return best, len(seen)

if __name__ == "__main__":
    ks = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [3]
    T = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    for k in ks:
        for t in range(1, T + 1):
            g, ns = G(t, k)
            print(f"k={k} t={t}  G(t)={g}  G(t)-t={g - t}  estados={ns}", flush=True)
