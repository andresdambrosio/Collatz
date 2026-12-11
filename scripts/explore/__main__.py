"""Motor de exploración (ronda 20). Uso:

  python3 -m scripts.explore juzgar                 corre el juez automático sobre toda la población
  python3 -m scripts.explore ingerir ARCHIVO.json   valida, juzga y suma ideas nuevas
  python3 -m scripts.explore frente                 frente de Pareto (rango 0) y rangos siguientes
  python3 -m scripts.explore mapa [SALIDA.md]       grilla MAP-Elites en markdown (por defecto a stdout)
  python3 -m scripts.explore encargo OP N GEN PREFIJO SALIDA.json [SEMILLA] [CUPO]   prompt para un generador
  python3 -m scripts.explore veredicto ARCHIVO.json agrega veredictos de jueces adversarios
       ([{"id":..., "juez":..., "estado":"VIOLA|AVISO|OK", "texto":..., "fuente":...,
          "puntajes": {opcional, corrige novedad/...}}])
Ver Ideas/explorador.md.
"""
from __future__ import annotations
import json
import sys
from pathlib import Path

from .genoma import OBJETOS, ARGUMENTOS, validar
from .jueces import juzgar, violas, avisos
from .seleccion import cargar, guardar, grilla, rangos, vector, OBJETIVOS
from .operadores import encargo

ABREV_A = {'potencial': 'pot', 'invariante': 'inv', 'minimo_contraejemplo': 'mín', 'ergodico': 'erg',
           'diofantico': 'dio', 'conteo': 'cont', 'certificado': 'cert', 'transferencia': 'transf'}


def mapa(pob) -> str:
    g, rg = grilla(pob), rangos(pob)
    por_id = {d['id']: d for d in pob}
    L = ["| objeto \\ argumento | " + " | ".join(ABREV_A[a] for a in ARGUMENTOS) + " |",
         "|---|" + "---|" * len(ARGUMENTOS)]
    for o in OBJETOS:
        fila = []
        for a in ARGUMENTOS:
            c = g[(o, a)]
            if c['elite']:
                s = f"**{c['elite']}** (r{rg[c['elite']]})"
            elif c['cerradas'] or c['muertas']:
                s = "✗" + str(len(c['cerradas']) + len(c['muertas']))
            else:
                s = "·"
            fila.append(s)
        L.append(f"| {o} | " + " | ".join(fila) + " |")
    n_viva = sum(1 for c in g.values() if c['elite'])
    n_expl = sum(1 for c in g.values() if c['elite'] or c['muertas'] or c['cerradas'])
    L += ["", f"Celdas con élite viva: {n_viva}/{len(g)}; exploradas (vivas o muertas): {n_expl}/{len(g)}.",
          "`**id** (rN)` = élite viva y su rango de Pareto; `✗k` = k ideas muertas o cerradas; `·` = sin explorar.",
          "", "## Frente de Pareto (rango 0)", "",
          "| id | nombre | celda | frente | violas/avisos | nov/fals/ret | días |", "|---|---|---|---|---|---|---|"]
    for i in sorted(i for i, r in rg.items() if r == 0):
        d = por_id[i]; p = d['puntajes']
        L.append(f"| {i} | {d['nombre']} | {d['objeto']}/{d['argumento']} | {'+'.join(d['frente'])} | "
                 f"{violas(d)}/{avisos(d)} | {p['novedad']}/{p['falsable']}/{p['retorno']} | {p['costo_dias']} |")
    muertas = [d for d in pob if d['estado'] == 'muerta']
    if muertas:
        L += ["", "## Muertas (con el testigo)", ""]
        for d in muertas:
            v = next(v for v in d['veredictos'] if v['estado'] == 'VIOLA')
            L.append(f"- {d['id']} {d['nombre']}: [{v['juez']}:{v.get('regla', '')}] {v['texto']}")
    return "\n".join(L) + "\n"


def main(args):
    if not args:
        print(__doc__); return
    cmd, pob = args[0], cargar()
    if cmd == 'juzgar':
        for d in pob:
            juzgar(d)
        guardar(pob)
        print(f"{len(pob)} ideas; vivas {sum(d['estado'] == 'viva' for d in pob)}, "
              f"muertas {sum(d['estado'] == 'muerta' for d in pob)}, cerradas {sum(d['estado'] == 'cerrada' for d in pob)}")
    elif cmd == 'ingerir':
        nuevas = json.loads(Path(args[1]).read_text(encoding='utf-8'))
        ids = {d['id'] for d in pob}
        for d in nuevas:
            d.setdefault('veredictos', []); d.setdefault('estado', 'pendiente'); d.setdefault('tipo', 'enfoque')
            d.setdefault('banderas', {'por_clases': False, 'radio': None, 'uniforme_afin': False})
            validar(d)
            if d['id'] in ids:
                raise SystemExit(f"id repetido: {d['id']}")
            juzgar(d)
            pob.append(d); ids.add(d['id'])
            print(f"{d['id']:8} {d['estado']:7} V{violas(d)} A{avisos(d)}  {d['nombre']}")
        guardar(pob)
    elif cmd == 'veredicto':
        por_id = {d['id']: d for d in pob}
        for v in json.loads(Path(args[1]).read_text(encoding='utf-8')):
            d = por_id[v.pop('id')]
            pts = v.pop('puntajes', None)
            if pts:
                d['puntajes'].update(pts)
            d['veredictos'].append(v)
            if v['estado'] == 'VIOLA' and d['estado'] in ('viva', 'pendiente'):
                d['estado'] = 'muerta'
        guardar(pob)
    elif cmd == 'frente':
        rg = rangos(pob)
        por_id = {d['id']: d for d in pob}
        print("objetivos:", OBJETIVOS)
        for i, r in sorted(rg.items(), key=lambda t: (t[1], t[0])):
            print(r, i, vector(por_id[i]), por_id[i]['nombre'])
    elif cmd == 'mapa':
        s = mapa(pob)
        if len(args) > 1:
            Path(args[1]).write_text(s, encoding='utf-8')
        else:
            print(s)
    elif cmd == 'encargo':
        op, n, gen, pref, sal = args[1], int(args[2]), int(args[3]), args[4], args[5]
        print(encargo(pob, op, n, gen, pref, sal, semilla=int(args[6]) if len(args) > 6 else 0,
                      cupo=int(args[7]) if len(args) > 7 else 0))
    else:
        print(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
