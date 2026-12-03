"""Punto de entrada: python3 -m scripts.idea_filter [ejemplos|triage|adversarios]."""
import sys
import time

from . import adversarios as adv
from .filtro import correr, informe


def main(args):
    que = args[0] if args else 'todo'
    t0 = time.time()
    objs = adv.construir(rapido=True)
    if que == 'adversarios':
        print(adv.resumen(objs))
        return
    grupos = []
    if que in ('todo', 'ejemplos'):
        from .ejemplos import EJEMPLOS
        grupos.append(("EJEMPLOS RESUELTOS (ideas ya muertas)", EJEMPLOS))
    if que in ('todo', 'triage'):
        from .triage import TRIAGE
        grupos.append(("TRIAGE COMPUTABLE", TRIAGE))
    for titulo, cands in grupos:
        print(f"\n######## {titulo} ########\n")
        for c in cands:
            print(informe(c, correr(c, objs)))
            print()
    print(f"[{time.time() - t0:.1f} s]")


if __name__ == "__main__":
    main(sys.argv[1:])
