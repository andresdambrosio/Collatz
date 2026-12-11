"""Juez automático: las barreras del proyecto como reglas sobre el genoma.

Cada regla cita el teorema o la observación que la respalda. VIOLA mata la idea tal cual (salvo que la idea
explique cómo la esquiva, y entonces tiene que declarar el ingrediente); AVISO no la mata.
Los jueces adversarios (subagentes: literatura, "¿también probaría 3x−1?") agregan veredictos con juez != 'auto'.
"""
from __future__ import annotations

REGLAS = []


def regla(codigo, fuente):
    def deco(f):
        REGLAS.append((codigo, fuente, f))
        return f
    return deco


@regla('F1', "5x+1 tiene ciclos y órbitas que crecen (idea_filter F1)")
def _tres(d, ing, fr):
    if 'tres' not in ing:
        return 'VIOLA', "no usa el 3: el mismo argumento valdría para 5x+1, que tiene ciclos"


@regla('F2', "ciclos −1, −5, −17 y sus sombras 2-ádicas (idea_filter F2; rondas 8, 10, 11)")
def _tamano(d, ing, fr):
    if not ({'tamano', 'signo'} & ing):
        return 'VIOLA', "no usa tamaño ni signo: no separa los ciclos negativos ni sus sombras positivas"


@regla('F6', "toda palabra periódica con 2^A > 3^k es un ciclo racional positivo (Böhm–Sontacchi)")
def _integralidad_ciclos(d, ing, fr):
    if 'ciclos' in fr and 'integralidad' not in ing:
        return 'VIOLA', "ataca ciclos sin usar la integralidad: no puede excluir ninguna palabra"


@regla('F7', "ronda 15, Observación 3: sin integralidad, vale para todo 3x+d")
def _integralidad_div(d, ing, fr):
    if 'divergencia' in fr and 'integralidad' not in ing:
        return 'AVISO', "divergencia sin integralidad: probaría lo mismo para todo 3x+d"


@regla('F4', "`Mixed.no_bounded_descent` (Collatz/MixedPoint.lean)")
def _radio(d, ing, fr):
    if d['banderas']['radio'] is not None:
        return 'VIOLA', f"radio acotado ({d['banderas']['radio']}): ningún radio fijo alcanza (puntos mixtos)"
    if 'largo_no_acotado' not in ing and d['objeto'] in ('orbita', 'arbol_inverso'):
        return 'AVISO', "no declara caminos de largo no acotado"


@regla('F5', "Kohl 2008; ronda 10 (déficit de 1 bit por paso impar)")
def _clases(d, ing, fr):
    if d['banderas']['por_clases']:
        return 'VIOLA', "potencial o regla por clases de restos: cerrado por Kohl y la ronda 10"


@regla('PB', "`PresburgerBarrier.no_presburger_ranking` (Collatz/Presburger.lean)")
def _presburger(d, ing, fr):
    if d['argumento'] == 'potencial' and 'multiplicacion' not in ing:
        return 'VIOLA', "función de rango sin multiplicación: ninguna definible en Presburger baja en cada paso"


@regla('KS', "`Conway.allReachOne_pi2Complete` (Kurtz–Simon, Collatz/KurtzSimonPi2.lean)")
def _uniforme(d, ing, fr):
    if d['banderas']['uniforme_afin']:
        return 'VIOLA', "método uniforme para toda función afín por tramos: el problema general es Π₂-completo"


@regla('F3', "casi todos ≠ todos (Tao 2019; ronda 9)")
def _puente(d, ing, fr):
    if d['puente'] == 'casi_todos_a_todos':
        if not d['mecanismo_puente'].strip():
            return 'VIOLA', "pasa de casi todos a todos sin decir cómo: ahí murieron todas las ideas de densidad"
        return 'AVISO', "el puente casi-todos → todos es el punto crítico; revisarlo a mano"
    if d['puente'] == 'local_a_global' and not d['mecanismo_puente'].strip():
        return 'VIOLA', "pasa de local a global sin mecanismo (barrera del punto mixto)"


@regla('RF', "Ideas/filtro_ideas.md: el filtro no ve reformulaciones")
def _reduccion(d, ing, fr):
    if d['puente'] == 'reduccion':
        return 'AVISO', "reduce a otro enunciado: verificar que no sea la conjetura reformulada"


@regla('MITAD', "collatz_iff: Collatz ⟺ sin ciclos ∧ sin divergencia")
def _mitad(d, ing, fr):
    if set(fr) == {'ciclos'}:
        return 'AVISO', "sólo ciclos: aunque funcione, no prueba Collatz sin la divergencia"


def juzgar(d: dict) -> list[dict]:
    """Veredictos automáticos (reemplaza los anteriores de juez 'auto'; conserva los de otros jueces)."""
    ing, fr = set(d['ingredientes']), set(d['frente'])
    nuevos = []
    if d['tipo'] != 'enfoque':
        nuevos.append({'juez': 'auto', 'regla': 'TIPO', 'estado': 'AVISO', 'fuente': 'genoma.TIPOS',
                       'texto': f"es {d['tipo']}, no un enfoque de prueba: vale por su retorno parcial"})
    for codigo, fuente, f in (REGLAS if d['tipo'] == 'enfoque' else []):
        r = f(d, ing, fr)
        if r:
            nuevos.append({'juez': 'auto', 'regla': codigo, 'estado': r[0], 'texto': r[1], 'fuente': fuente})
    nuevos += _predicado(d)
    d['veredictos'] = [v for v in d['veredictos'] if v['juez'] != 'auto'] + nuevos
    if d['estado'] in ('pendiente', 'viva'):
        d['estado'] = 'muerta' if violas(d) else 'viva'
    return nuevos


def _predicado(d: dict) -> list[dict]:
    """Si la idea trae `predicado: "modulo:funcion"` (que devuelve una idea_filter.Candidata), corre el filtro."""
    ref = d.get('predicado')
    if not ref:
        return []
    import importlib
    from ..idea_filter.filtro import correr
    mod, fn = ref.split(':')
    cand = getattr(importlib.import_module(mod), fn)()
    out = []
    for h in correr(cand):
        if h.estado in ('REFUTADA', 'VIOLA'):
            out.append({'juez': 'auto', 'regla': 'filtro:' + h.criterio, 'estado': 'VIOLA', 'texto': h.texto,
                        'fuente': 'scripts/idea_filter'})
    return out


def violas(d: dict) -> int:
    return sum(1 for v in d['veredictos'] if v['estado'] == 'VIOLA')


def avisos(d: dict) -> int:
    return sum(1 for v in d['veredictos'] if v['estado'] == 'AVISO')
