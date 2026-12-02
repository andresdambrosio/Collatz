"""Certificado de Farey para la cota de ciclos (Eliahou paramétrico).

Un ciclo no trivial de Syracuse con k pasos impares y A totales, con todos sus elementos >= M, cumple
A/k en (alpha, beta], alpha = log2 3, beta = log2(3 + 1/M). Buscamos vecinos de Farey p/q < alpha < beta < p'/q'
(q p' - p q' = 1) por Stern–Brocot: toda fracción estrictamente entre ellos tiene denominador >= q + q'.
Uso: python3 scripts/eliahou_cert.py M [M ...]   (M puede ser una expresión, p. ej. 2**71)
"""
import sys
from mpmath import mp, mpf, log
mp.dps = 80

def cert(M):
    a = log(3) / log(2)
    b = log(3 + mpf(1) / M) / log(2)
    p, q, P, Q = 1, 1, 2, 1          # 1/1 < alpha < 2/1
    while True:
        mp_, mq = p + P, q + Q       # mediante
        x = mpf(mp_) / mq
        if x <= a: p, q = mp_, mq    # mediante a la izquierda del intervalo
        elif x > b: P, Q = mp_, mq   # a la derecha
        else: return p, q, P, Q, mq  # la mediante cae en (alpha, beta]: listo
        # acelerar: saltos en bloque (Stern–Brocot con cocientes)
        if x <= a:
            # cuántas veces seguimos a la izquierda: p+t*P / q+t*Q <= a
            t = int((a * q - p) / (P - a * Q)) if P - a * Q > 0 else 0
            if t > 1: p, q = p + (t - 1) * P, q + (t - 1) * Q
        else:
            t = int((P - b * Q) / (b * q - p)) if b * q - p > 0 else 0
            if t > 1: P, Q = P + (t - 1) * p, Q + (t - 1) * q

if __name__ == "__main__":
    for s in sys.argv[1:]:
        M = eval(s)
        p, q, P, Q, K = cert(M)
        assert Q * p + 1 == q * P, "no son vecinos de Farey"
        print(f"M={s}: p/q={p}/{q}  p'/q'={P}/{Q}  cota k >= q+q' = {K}")
