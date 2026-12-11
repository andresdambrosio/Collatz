"""Población, frente de Pareto y grilla MAP-Elites (objeto × argumento)."""
from __future__ import annotations
import json
from pathlib import Path

from .genoma import OBJETOS, ARGUMENTOS, validar
from .jueces import violas, avisos

DATOS = Path(__file__).parent / 'data' / 'poblacion.json'

# Objetivos (todos a maximizar). Ver Ideas/explorador.md.
OBJETIVOS = ('sin_violas', 'novedad', 'falsable', 'retorno', 'divergencia', 'barata')


def cargar(ruta: Path = DATOS) -> list[dict]:
    if not ruta.exists():
        return []
    pob = json.loads(ruta.read_text(encoding='utf-8'))
    for d in pob:
        validar(d)
    return pob


def guardar(pob: list[dict], ruta: Path = DATOS) -> None:
    ids = [d['id'] for d in pob]
    dup = {i for i in ids if ids.count(i) > 1}
    if dup:
        raise ValueError(f"ids repetidos: {dup}")
    for d in pob:
        validar(d)
    ruta.parent.mkdir(parents=True, exist_ok=True)
    ruta.write_text(json.dumps(pob, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')


def vector(d: dict) -> tuple:
    p = d['puntajes']
    return (-violas(d), p['novedad'], p['falsable'], p['retorno'],
            1 if 'divergencia' in d['frente'] else 0, -p['costo_dias'])


def domina(a: tuple, b: tuple) -> bool:
    return all(x >= y for x, y in zip(a, b)) and any(x > y for x, y in zip(a, b))


def rangos(pob: list[dict]) -> dict:
    """Ordenamiento no dominado: rango 0 = frente de Pareto. Sólo ideas vivas o pendientes."""
    vivas = [d for d in pob if d['estado'] in ('viva', 'pendiente')]
    vec = {d['id']: vector(d) for d in vivas}
    resto, r, out = set(vec), 0, {}
    while resto:
        frente = {i for i in resto if not any(domina(vec[j], vec[i]) for j in resto if j != i)}
        for i in frente:
            out[i] = r
        resto -= frente
        r += 1
    return out


def clave(d: dict, rg: dict) -> tuple:
    """Para elegir la élite de una celda: menor rango, luego mayor suma de puntajes, menos avisos."""
    p = d['puntajes']
    return (rg.get(d['id'], 99), -(p['novedad'] + p['falsable'] + p['retorno']), avisos(d))


def grilla(pob: list[dict]) -> dict:
    """celda (objeto, argumento) -> {'elite': id | None, 'vivas': [...], 'muertas': [...], 'cerradas': [...]}."""
    rg = rangos(pob)
    g = {(o, a): {'elite': None, 'vivas': [], 'muertas': [], 'cerradas': []} for o in OBJETOS for a in ARGUMENTOS}
    for d in pob:
        c = g[(d['objeto'], d['argumento'])]
        {'viva': c['vivas'], 'pendiente': c['vivas'], 'muerta': c['muertas'], 'cerrada': c['cerradas']}[
            d['estado']].append(d)
    for c in g.values():
        if c['vivas']:
            c['elite'] = min(c['vivas'], key=lambda d: clave(d, rg))['id']
    return g


def vacias(pob: list[dict]) -> list[tuple]:
    """Celdas sin ninguna idea viva (las cerradas/muertas cuentan como exploradas, pero no como cubiertas)."""
    return [k for k, c in grilla(pob).items() if not c['vivas']]


def sin_explorar(pob: list[dict]) -> list[tuple]:
    """Celdas donde no hay ninguna idea, ni viva ni muerta."""
    return [k for k, c in grilla(pob).items() if not (c['vivas'] or c['muertas'] or c['cerradas'])]
