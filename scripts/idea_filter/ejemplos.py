"""Ejemplos resueltos: ideas que el laboratorio ya mató, codificadas como candidatas. El filtro las tiene que atrapar.

1. Descenso de radio acotado (rondas 1, 11 C, 12).
2. Potencial por clases log₂ x + c·(tira final de unos) (rondas 10, 11 A).
3. "Toda órbita que no llega a 1 visita la clase forzada {3} mod 4" como ruta a la prueba (ronda 15, Forced.lean).
4. Ciclos sólo por tamaño: el sándwich A/k ∈ (log₂3, log₂(3 + 1/x_min)] (barrera de Dirichlet).
5. Cota de largo de ciclo "k ≥ 15 601" leída como si fuera sólo tamaño (ingenua) y bien leída (con integralidad).
"""
from __future__ import annotations
import math
from fractions import Fraction

from .filtro import Candidata


def _menor_en_B(B):
    def P(sis, n):
        x0 = sis.tamano(n)
        if 0 < x0 <= 2:
            return True
        m = n
        for _ in range(B):
            m = sis.paso(m)
            if sis.tamano(m) < x0:
                return True
        return False
    return P


def _tira_unos(r: int, tope: int = 12) -> int:
    t = 0
    while r & 1 and t < tope:
        r >>= 1
        t += 1
    return t


def _phi_por_clases(c: float):
    def phi(sis, n):
        return math.log2(abs(sis.tamano(n))) + c * _tira_unos(sis.residuo(n, 2 ** 12))

    def P(sis, n):
        if n % 2 == 0 or abs(sis.tamano(n)) <= 1:
            return True
        m = sis.paso(n)
        while m % 2 == 0:
            m = sis.paso(m)
        return phi(sis, m) < phi(sis, n)
    return P


def _visita(mod: int, clase: set, pasos: int = 6000):
    def P(sis, n):
        m, vistos = n, set()
        for _ in range(pasos):
            if sis.residuo(m, mod) in clase:
                return True
            if sis.tamano(m) == 1:
                return True  # llegó a 1
            if m in vistos:
                return False  # órbita periódica que no visita la clase
            vistos.add(m)
            m = sis.paso(m)
        return None
    return P


def _datos_ciclo(sis, ciclo):
    A = len(ciclo)
    k = sum(m % 2 for m in ciclo)
    xmin = min(Fraction(m, sis.d) for m in ciclo)
    return A, k, xmin


def _sandwich(sis, ciclo):
    """Excluye el ciclo si viola log₂a < A/k ≤ log₂(a + 1/x_min). Es una identidad: nunca excluye uno real."""
    A, k, xmin = _datos_ciclo(sis, ciclo)
    if xmin <= 0 or k == 0:
        return False
    return not (math.log2(sis.a) < A / k <= math.log2(sis.a + 1 / float(xmin)) + 1e-12)


def _cota_largo_ingenua(sis, ciclo):
    """'Un ciclo no trivial tiene k ≥ 15 601': excluye todo ciclo positivo con k < 15 601."""
    if sis.a != 3 or sis.acarreo is not None:
        return False  # la cota es un enunciado sobre 3x+1
    A, k, xmin = _datos_ciclo(sis, ciclo)
    return xmin > 0 and k < 15601


def _cota_largo_bien(sis, ciclo):
    """Versión correcta: si x_min es un entero positivo < 81 788 928 desciende (verificado en Lean), absurdo;
    si es entero ≥ 81 788 928, el sándwich fuerza k ≥ 15 601. Si x_min no es entero, no dice nada."""
    if sis.a != 3 or sis.acarreo is not None:
        return False  # la verificación hasta 81 788 928 es del mapa 3x+1
    A, k, xmin = _datos_ciclo(sis, ciclo)
    if xmin <= 1 or xmin.denominator != 1:
        return False  # x_min = 1 es el ciclo trivial
    return xmin < 81788928 or k < 15601


EJEMPLOS = [
    Candidata("Descenso de radio acotado (B = 30)",
              "todo n ≥ 3 tiene un número menor entre sus próximos 30 estados",
              'orbita', {'ciclos', 'divergencia'}, {'tamano'}, _menor_en_B(30), radio=30,
              ronda="ronda 1, 11 C, 12"),
    Candidata("Potencial por clases log₂x + 0,5·(tira final de unos)",
              "Φ baja en cada paso de Syracuse",
              'orbita', {'ciclos', 'divergencia'}, {'tamano'}, _phi_por_clases(0.5), por_clases=True,
              ronda="ronda 10, 11 A"),
    Candidata("Visitar la clase forzada {3} mod 4",
              "toda órbita que no llega a 1 visita 3 mod 4 (Forced.lean); usarlo como ruta a la prueba",
              'orbita', {'ciclos', 'divergencia'}, {'tamano', 'integralidad'}, _visita(4, {3}),
              ronda="ronda 15 (Forced/Certs.lean)"),
    Candidata("Ciclos por tamaño (sándwich)",
              "un ciclo exige log₂3 < A/k ≤ log₂(3 + 1/x_min): excluir los que no lo cumplen",
              'ciclo', {'ciclos'}, {'tamano', 'tres'}, _sandwich, ronda="docs/prior_art_global.md §1 (Dirichlet)"),
    Candidata("Cota de largo leída como sólo tamaño",
              "todo ciclo tiene k ≥ 15 601, así que se excluyen los cortos",
              'ciclo', {'ciclos'}, {'tamano', 'tres'}, _cota_largo_ingenua, ronda="(versión ingenua de CycleBound)"),
    Candidata("Cota de largo bien leída (cycle_period_ge_15601)",
              "x_min entero: si < 81 788 928 desciende; si no, k ≥ 15 601",
              'ciclo', {'ciclos'}, {'tamano', 'tres', 'integralidad'}, _cota_largo_bien,
              ronda="Collatz/CycleBound (Lean)"),
]
