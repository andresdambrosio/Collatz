"""Genoma de una idea (enfoque hacia Collatz) y su validación.

Cada idea es un punto en un espacio de ejes discretos. Dos ejes (objeto × argumento) forman la grilla de
MAP-Elites; los demás describen qué usa la idea y por dónde tiene que pasar. Ver Ideas/explorador.md.
"""
from __future__ import annotations

OBJETOS = {
    'orbita': "una órbita concreta o todas, paso a paso",
    'arbol_inverso': "el árbol de predecesores de 1 (o de n): conteo, estructura, crecimiento",
    'ciclo': "las ecuaciones de un ciclo hipotético (palabras de paridad, Böhm–Sontacchi)",
    'medida': "densidades, medidas, distribución de residuos o de órbitas",
    'extension': "extensiones del mapa: ℤ₂, ℤ₃, adeles, ℂ, ℝ, polinomios",
    'automata': "palabras, autómatas, transductores, reescritura (base 2, base 3, acarreos)",
    'logica': "lógica y computabilidad: independencia, complejidad, decidibilidad",
}
ARGUMENTOS = {
    'potencial': "función de rango / Lyapunov que baja",
    'invariante': "cantidad o propiedad conservada o monótona",
    'minimo_contraejemplo': "contraejemplo mínimo, compacidad, descenso infinito",
    'ergodico': "ergódico / probabilístico / martingala / entropía",
    'diofantico': "aproximación diofántica, formas lineales en logaritmos, aritmética de 2 y 3",
    'conteo': "conteo, combinatoria, desigualdades en diferencias",
    'certificado': "certificado computacional verificable (SAT, LP, interpretaciones)",
    'transferencia': "teorema de otro problema transportado (Furstenberg, Mahler, Erdős, ...)",
}
PUENTES = {
    'no_necesita': "el argumento ya es para todo n",
    'casi_todos_a_todos': "pasa de casi todo n a todo n (donde murieron casi todas las ideas)",
    'local_a_global': "pasa de información local (residuos, radio, ventana) a global",
    'finito_a_infinito': "pasa de una verificación finita a todos los n",
    'reduccion': "reduce a otro enunciado (riesgo: reformulación de la conjetura)",
}
FRENTES = {'ciclos', 'divergencia'}
INGREDIENTES = {
    'tres': "usa que el multiplicador es 3 (no vale para 5x+1)",
    'signo': "usa el signo (no vale para los ciclos negativos)",
    'tamano': "usa el tamaño real, no sólo restos o promedios",
    'integralidad': "usa que los iterados son enteros (no vale para ciclos racionales ni 3x+d)",
    'largo_no_acotado': "usa caminos de largo no acotado",
    'multiplicacion': "usa multiplicación de verdad (fuera de Presburger)",
}
TIPOS = {
    'enfoque': "pretende ser (parte de) una prueba: las barreras se le aplican",
    'barrera': "pretende probar que una clase de métodos NO alcanza",
    'juguete': "modelo resuelto o controlado que aísla un ingrediente",
    'dato': "experimento o medición que informa a otras ideas",
    'lema': "resultado parcial verdadero para una clase de órbitas; no pretende cerrar Collatz solo",
}
OPERADORES = {'semilla', 'mutacion', 'cruce', 'transferencia', 'inversion', 'historia'}
ESTADOS = {'viva', 'muerta', 'cerrada', 'pendiente'}

CAMPOS = {
    'id': str, 'nombre': str, 'tipo': str, 'generacion': int, 'operador': str, 'padres': list,
    'objeto': str, 'argumento': str, 'puente': str, 'mecanismo_puente': str,
    'frente': list, 'ingredientes': list, 'banderas': dict,
    'transferencia': (str, type(None)), 'afirmacion': str, 'experimento': str, 'retorno_parcial': str,
    'estado': str, 'veredictos': list, 'puntajes': dict, 'fuente': str,
}
BANDERAS = {'por_clases': bool, 'radio': (int, type(None)), 'uniforme_afin': bool}
PUNTAJES = {'novedad': int, 'falsable': int, 'retorno': int, 'costo_dias': (int, float)}


def nueva(**kw) -> dict:
    """Idea con valores por defecto; valida al final."""
    d = {
        'padres': [], 'mecanismo_puente': '', 'banderas': {'por_clases': False, 'radio': None,
                                                           'uniforme_afin': False},
        'transferencia': None, 'experimento': '', 'retorno_parcial': '', 'estado': 'pendiente',
        'veredictos': [], 'puntajes': {'novedad': 0, 'falsable': 0, 'retorno': 0, 'costo_dias': 1},
        'fuente': '', 'generacion': 0, 'operador': 'semilla', 'tipo': 'enfoque',
    }
    d.update(kw)
    validar(d)
    return d


def validar(d: dict) -> None:
    for k, t in CAMPOS.items():
        if k not in d:
            raise ValueError(f"{d.get('id')}: falta el campo {k}")
        if not isinstance(d[k], t):
            raise ValueError(f"{d.get('id')}: {k} tiene tipo {type(d[k]).__name__}")
    i = d['id']
    if d['objeto'] not in OBJETOS: raise ValueError(f"{i}: objeto {d['objeto']}")
    if d['argumento'] not in ARGUMENTOS: raise ValueError(f"{i}: argumento {d['argumento']}")
    if d['puente'] not in PUENTES: raise ValueError(f"{i}: puente {d['puente']}")
    if not d['frente'] or not set(d['frente']) <= FRENTES: raise ValueError(f"{i}: frente {d['frente']}")
    if not set(d['ingredientes']) <= set(INGREDIENTES):
        raise ValueError(f"{i}: ingredientes desconocidos {set(d['ingredientes']) - set(INGREDIENTES)}")
    if d['tipo'] not in TIPOS: raise ValueError(f"{i}: tipo {d['tipo']}")
    if d['operador'] not in OPERADORES: raise ValueError(f"{i}: operador {d['operador']}")
    if d['estado'] not in ESTADOS: raise ValueError(f"{i}: estado {d['estado']}")
    for k, t in BANDERAS.items():
        if not isinstance(d['banderas'].get(k), t): raise ValueError(f"{i}: bandera {k}")
    for k, t in PUNTAJES.items():
        if not isinstance(d['puntajes'].get(k), t): raise ValueError(f"{i}: puntaje {k}")
    for k in ('novedad', 'falsable', 'retorno'):
        if not 0 <= d['puntajes'][k] <= 3: raise ValueError(f"{i}: {k} fuera de 0..3")
