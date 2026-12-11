"""Operadores de variación: arman el encargo (prompt) para un generador (subagente o humano).

Los generadores devuelven ideas en JSON con el esquema de genoma.py; `ingerir` las valida, las juzga y las suma.
Operadores:
  mutacion       cambiar uno o dos ejes de una élite, manteniendo lo que la hacía sobrevivir
  cruce          combinar los ingredientes de dos élites de celdas distintas
  transferencia  traer la técnica de un problema análogo resuelto a una celda vacía
  inversion      tomar una barrera como especificación ("hace falta X") y construir ideas que tengan X por diseño
  semilla        llenar celdas sin explorar
"""
from __future__ import annotations
import json
import random

from .genoma import OBJETOS, ARGUMENTOS, PUENTES, INGREDIENTES
from .jueces import REGLAS
from .seleccion import grilla, rangos, sin_explorar, vacias

TRANSFERENCIAS = [
    "Furstenberg ×2×3 (rigidez de medidas invariantes; Rudolph, Host)",
    "Mahler 3/2 y Flatto–Lagarias–Pollington (partes fraccionarias de ξ(3/2)^n)",
    "Erdős: 2^n en base 3 omite el dígito 2 (Lagarias, Narkiewicz, Dupuy–Weirich)",
    "Krasikov–Lagarias: desigualdades en diferencias para el árbol inverso (programas lineales)",
    "Tao 2019: medidas de Syracuse casi invariantes, densidad logarítmica",
    "Problema de Bernstein–Lagarias: conjugación 2-ádica Φ de Collatz con el shift",
    "Teoría de Baker y formas lineales en logaritmos (lo usado para ciclos)",
    "Terminación de sistemas de reescritura (YAH, interpretaciones matriciales, arcticas)",
    "Dinámica holomorfa y conjuntos de Julia de extensiones enteras (Letherman–Schleicher–Wood)",
    "Problemas resueltos de 'casi todos ⇒ todos' (p. ej. Green–Tao vía transferencia, Kakeya en cuerpos finitos)",
    "Teoría de grupos: grupos generados por las ramas inversas, crecimiento, amenabilidad",
    "Teoría de números p-ádica: ceros de series de potencias, Skolem–Mahler–Lech",
]

ESQUEMA = {
    "id": "g<gen>-<letra><n>, único (lo asigna el generador con su prefijo)",
    "nombre": "nombre corto",
    "tipo": "enfoque | barrera | juguete | dato | lema (las reglas de barrera sólo se aplican a 'enfoque')",
    "generacion": "entero",
    "operador": "semilla | mutacion | cruce | transferencia | inversion",
    "padres": ["ids de las élites usadas"],
    "objeto": "|".join(OBJETOS),
    "argumento": "|".join(ARGUMENTOS),
    "puente": "|".join(PUENTES),
    "mecanismo_puente": "cómo se cruza el puente (vacío sólo si puente = no_necesita)",
    "frente": ["ciclos y/o divergencia"],
    "ingredientes": ["subconjunto de: " + ", ".join(INGREDIENTES) + " — SÓLO los que el argumento usa de verdad"],
    "banderas": {"por_clases": False, "radio": None, "uniforme_afin": False},
    "transferencia": "fuente si es una transferencia, si no null",
    "afirmacion": "qué afirma, en una o dos oraciones precisas",
    "experimento": "experimento falsable en ≤ 1 día (cómputo concreto) que la mataría o la sostendría",
    "retorno_parcial": "qué teorema, barrera o dato queda aunque la idea falle",
    "estado": "pendiente",
    "veredictos": [],
    "puntajes": {"novedad": "0..3", "falsable": "0..3", "retorno": "0..3", "costo_dias": "número"},
    "fuente": "de dónde sale (paper, ronda, analogía)",
}


def reglas_texto() -> str:
    return "\n".join(f"- {c}: {f}" for c, f, _ in REGLAS)


CONTEXTO_RESULTADOS = """Piezas ya probadas que se pueden usar como ingredientes (citar el teorema):
- `Liouville2.liouville` (Lean): si las primeras p·j paridades de n repiten un bloque de largo p con k impares y
  T^p n ≠ n, entonces 2^(p(j−1)) ≤ (3/2)^k (n+1). `no_long_square`: ningún cuadrado inicial de período > 2,41·log₂(n+1)
  salvo en un ciclo. Con ADQZ 2001: ninguna órbita entera tiene palabra de paridad sturmiana.
- `PresburgerBarrier.no_presburger_ranking` (Lean) y la barrera de Skolem g1-i6 (en papel, vía Maynard 2016): un rango
  no puede ser definible sólo con + ni sólo con ×; tiene que mezclar los dos.
- Densidad: Terras/Korec en Lean (casi todo n desciende); Tao 2019 (casi todo n en densidad logarítmica llega cerca de 1).
- Ciclos: no hay m-ciclos con m ≤ 3 (condicional a Laurent 2008, en Lean); período ≥ 190 537 (native_decide).
- Lo que NO hay: ningún enfoque pointwise para la divergencia. Esa es la prioridad."""


def encargo(pob: list[dict], op: str, n: int, gen: int, prefijo: str, salida: str, semilla: int = 0,
            cupo: int = 0) -> str:
    rnd = random.Random(semilla)
    g = grilla(pob)
    rg = rangos(pob)
    elites = [next(d for d in pob if d['id'] == c['elite']) for c in g.values() if c['elite']]
    elites.sort(key=lambda d: rg.get(d['id'], 99))
    huecos = sin_explorar(pob) or vacias(pob)
    rnd.shuffle(huecos)
    muertas = [d for d in pob if d['estado'] in ('muerta', 'cerrada')]

    partes = [
        f"# Encargo de generación ({op}), generación {gen}",
        "Proyecto: buscar enfoques NUEVOS hacia la conjetura de Collatz (problema abierto). No buscamos una prueba "
        "en este paso: buscamos ideas bien definidas, falsables en un día, que esquiven las barreras conocidas.",
        "## Ejes del genoma",
        "Objetos: " + "; ".join(f"`{k}` ({v})" for k, v in OBJETOS.items()),
        "Argumentos: " + "; ".join(f"`{k}` ({v})" for k, v in ARGUMENTOS.items()),
        "Puentes: " + "; ".join(f"`{k}` ({v})" for k, v in PUENTES.items()),
        "Ingredientes: " + "; ".join(f"`{k}` ({v})" for k, v in INGREDIENTES.items()),
        "## Barreras (el juez automático aplica estas reglas; una idea que viola alguna muere)",
        reglas_texto(),
        "Declarar un ingrediente obliga: el argumento tiene que usarlo de verdad, y el juez adversario lo va a "
        "controlar. No declares ingredientes de adorno.",
        "## Ya explorado (no repetir; se puede mutar si se cambia lo que la mató)",
        "\n".join(f"- {d['id']} [{d['objeto']}/{d['argumento']}] {d['nombre']}: {d['estado']}"
                  + (f" — {d['retorno_parcial'][:120]}" if d['retorno_parcial'] else '') for d in muertas[:60]),
    ]
    if op in ('mutacion', 'cruce') and elites:
        partes += ["## Padres (élites actuales)",
                   "\n".join(json.dumps({k: d[k] for k in ('id', 'nombre', 'objeto', 'argumento', 'puente',
                                                            'frente', 'ingredientes', 'afirmacion')},
                                        ensure_ascii=False) for d in elites[:8])]
    if op == 'transferencia':
        partes += ["## Fuentes de transferencia sugeridas (podés usar otras)",
                   "\n".join("- " + t for t in TRANSFERENCIAS)]
    if op == 'inversion':
        partes += ["## Inversión de barreras",
                   "Elegí barreras de la lista y construí ideas que tengan POR DISEÑO lo que la barrera exige "
                   "(p. ej. PB: un ranking que use multiplicación de verdad; F4: caminos de largo no acotado con un "
                   "mecanismo explícito; F6: integralidad usada de forma no local)."]
    partes += [
        "## Celdas objetivo (objeto, argumento): priorizalas",
        ", ".join(f"({o}, {a})" for o, a in huecos[:max(n, 6)]),
        "## Contexto: resultados nuevos",
        CONTEXTO_RESULTADOS,
        f"## Pedido",
        f"Generá {n} ideas distintas. Al menos la mitad tiene que tener 'divergencia' en el frente. "
        + (f"CUPO: al menos {cupo} de las {n} ideas tienen que ser de tipo 'enfoque' (pretenden ser parte de una "
         "prueba, con un puente explícito hacia 'todo n'). Barreras, datos y juguetes sólo para completar. " if cupo else "")
        + "Puntajes honestos: novedad 3 = no la encontrás en la literatura que conocés; falsable 3 = el experimento "
        "decide en horas; retorno 3 = aunque falle deja un teorema o una barrera nueva.",
        f"Usá ids `{prefijo}1`, `{prefijo}2`, ... y generacion = {gen}.",
        f"Escribí SOLO un arreglo JSON de ideas en el archivo `{salida}` (UTF-8). Esquema de cada idea:",
        "```json\n" + json.dumps(ESQUEMA, ensure_ascii=False, indent=1) + "\n```",
        "Respondé con un resumen de una línea por idea.",
    ]
    return "\n\n".join(partes)
