"""Triage computable: las ideas de Ideas/filtro_ideas.md que se pueden escribir como candidatas.

Las demás (S-unidades, o-minimalidad, operadores de transferencia, etc.) se razonan a mano en la nota, criterio por
criterio. Cada candidata declara los ingredientes que su prueba **tendría** que usar; el filtro chequea si eso es
coherente con los adversarios. Cuando la idea no trae una prueba (es un enunciado más fuerte), se declaran todos los
ingredientes: así se ve que el filtro no detecta reformulaciones (es necesario, no suficiente).
"""
from __future__ import annotations
import math
import random
from fractions import Fraction

from .filtro import Candidata
from .sistemas import es_balanceada, palabra, COLLATZ

TODOS = {'tres', 'signo', 'tamano', 'integralidad', 'largo_no_acotado'}
LOG3_2 = math.log(2) / math.log(3)  # densidad mínima de impares de una órbita divergente (≈ 0,6309)


# T01: palabras de Christoffel/Sturm para ciclos -----------------------------------------------------------
def _no_balanceada(sis, ciclo):
    """Excluye el ciclo si su palabra de paridades no es balanceada."""
    return not es_balanceada(palabra(sis, ciclo))


# T02: bloques paradójicos (Rozier–Terracol) --------------------------------------------------------------
def _sin_paradojas_largas(L0=100, L1=400):
    def P(sis, n):
        """No hay bloque paradójico de largo k ∈ (L0, L1] desde n: a^j < 2^k y T^k(n) ≥ n."""
        x0 = sis.tamano(n)
        m, j = n, 0
        for k in range(1, L1 + 1):
            if m % 2:
                j += 1
            m = sis.paso(m)
            if k > L0 and sis.a ** j < 2 ** k and sis.tamano(m) >= x0:
                return False
            if sis.tamano(m) == 1 and sis.es_collatz():
                return True
        return True
    return P


# T03: tiempo de parada total ≤ C log₂ n ------------------------------------------------------------------
def _parada_log(C=20, tope=20000):
    def P(sis, n):
        x0 = sis.tamano(n)
        if x0 <= 2:
            return True
        m = n
        for t in range(1, tope):
            m = sis.paso(m)
            if sis.tamano(m) == 1:
                return t <= C * math.log2(x0)
            if t > C * math.log2(x0):
                return False
        return None
    return P


# T04: excursión máxima ≤ n³ --------------------------------------------------------------------------------
def _excursion(e=3.0, tope=20000):
    def P(sis, n):
        x0 = sis.tamano(n)
        if x0 <= 2:
            return True
        m, vistos = n, set()
        for _ in range(tope):
            m = sis.paso(m)
            if sis.tamano(m) > x0 ** e:
                return False
            if sis.tamano(m) <= 2 or m in vistos:
                return True
            vistos.add(m)
        return None
    return P


# T05: integralidad chequeada palabra por palabra ----------------------------------------------------------
def _no_entero(sis, ciclo):
    """Excluye el ciclo si x_min no es entero (para el 3x+1 verdadero)."""
    if sis.a != 3 or sis.acarreo is not None:
        return False
    xmin = min(Fraction(m, sis.d) for m in ciclo)
    return xmin.denominator != 1  # se 'excluye' por no ser entero: tautológico


# T06: potencial "aprendido" con rasgos de la escritura binaria --------------------------------------------
def _rasgos(sis, n):
    r = sis.residuo(n, 2 ** 16)
    unos = 0
    while r & 1 and unos < 16:
        r >>= 1
        unos += 1
    return math.log2(abs(sis.tamano(n))), bin(sis.residuo(n, 2 ** 16)).count('1') / 16, unos


def _potencial_aprendido(a, b):
    def phi(sis, n):
        l, pc, u = _rasgos(sis, n)
        return l + a * pc + b * u

    def P(sis, n):
        if n % 2 == 0 or abs(sis.tamano(n)) <= 1:
            return True
        m = sis.paso(n)
        while m % 2 == 0:
            m = sis.paso(m)
        return phi(sis, m) < phi(sis, n)
    return P


def _ajustar_potencial():
    """Búsqueda en grilla (el 'aprendizaje'): minimiza fallas en una muestra de impares."""
    rnd = random.Random(5)
    muestra = [rnd.getrandbits(48) | 1 for _ in range(400)]
    mejor = None
    for a in [x / 2 for x in range(-6, 7)]:
        for b in [x / 4 for x in range(0, 9)]:
            P = _potencial_aprendido(a, b)
            f = sum(not P(COLLATZ, n) for n in muestra)
            if mejor is None or f < mejor[0]:
                mejor = (f, a, b)
    return mejor


# T07: ventanas de densidad (gran desvío + tamaño) ---------------------------------------------------------
def _ventanas(W=48, L=300):
    def P(sis, n):
        """En los primeros L pasos, ninguna ventana de W pasos tiene densidad de impares ≥ log₃2."""
        par = []
        m = n
        for _ in range(L):
            par.append(m % 2)
            if sis.tamano(m) == 1:
                break
            m = sis.paso(m)
        for i in range(0, max(1, len(par) - W)):
            if sum(par[i:i + W]) >= LOG3_2 * W and len(par[i:i + W]) == W:
                return False
        return True
    return P


_f, _a, _b = _ajustar_potencial()

TRIAGE = [
    Candidata("T01 Christoffel: un ciclo tiene palabra balanceada",
              "si la palabra de un ciclo tiene que ser sturmiana, Steiner/Baker (1 pico) la excluye",
              'ciclo', {'ciclos'}, {'tres', 'tamano'}, _no_balanceada),
    Candidata("T02 Bloques paradójicos (Rozier–Terracol)",
              "no hay bloques paradójicos de largo > 100; un ciclo positivo daría uno en cada múltiplo del período",
              'orbita', {'ciclos'}, TODOS, _sin_paradojas_largas(),
              nota="pasa, pero la finitud es heurística (Rozier–Terracol) y abarca 'no hay ciclos': vale como lema objetivo"),
    Candidata("T03 Parada total ≤ 20 log₂ n",
              "enunciado más fuerte que Collatz, chequeable por certificado; sin prueba",
              'orbita', {'ciclos', 'divergencia'}, TODOS, _parada_log(),
              nota="REFORMULACIÓN más fuerte: pasa el filtro porque es verdadera hasta donde se sabe, no porque haya método"),
    Candidata("T04 Excursión ≤ n³",
              "la excursión futura acotada (ingrediente mínimo de la ronda 11 A)",
              'orbita', {'divergencia'}, TODOS, _excursion(),
              nota="REFORMULACIÓN: que la excursión sea finita es 'no hay divergencia' (ronda 11 A)"),
    Candidata("T05 Integralidad palabra por palabra",
              "para cada palabra, chequear que S/(2^A − 3^k) no es entero",
              'ciclo', {'ciclos'}, {'tres', 'tamano', 'integralidad', 'signo'}, _no_entero,
              nota="TAUTOLOGÍA por palabra: correcta, pero hay ~2^A palabras por largo; no es un argumento uniforme"),
    Candidata(f"T06 Potencial aprendido log₂x + {_a}·popcount16 + {_b}·tira de unos",
              f"rasgos de la escritura binaria ajustados en una muestra ({_f}/400 fallas en el ajuste)",
              'orbita', {'ciclos', 'divergencia'}, {'tres', 'tamano'}, _potencial_aprendido(_a, _b),
              por_clases=True),
    Candidata("T07 Ventanas de densidad (gran desvío)",
              "ninguna ventana de 48 pasos tiene densidad de impares ≥ log₃2 (lo que exige divergir)",
              'orbita', {'divergencia'}, {'tres', 'tamano'}, _ventanas(),
              nota="las ventanas atípicas son frecuentes a escala finita: la restricción de divergencia es asintótica"),
]
