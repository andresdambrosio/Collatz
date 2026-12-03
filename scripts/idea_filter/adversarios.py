"""Biblioteca de adversarios: objetos contra los que toda idea tiene que comportarse bien.

Hay tres tipos de objeto:
- 'verdad':  enteros positivos de 3x+1 (llegan a 1, verificado). Si la idea afirma "P(n) para todo n > 0",
             P tiene que valer en ellos. Si falla, la idea queda **refutada** (con un contraejemplo concreto).
             Son ralos (densidad 0): una idea que pasa la muestra al azar y falla acá viola F3.
- 'contra':  un ciclo o una órbita que crece, de un sistema emparentado (5x+1, 3x+1 en negativos, 3x+d, C_k).
             Si P vale en todos sus puntos, P es compatible con un contraejemplo y **no implica** la conclusión.
             Si P falla, la prueba de P tiene que usar el ingrediente que separa (`ingrediente`).
- 'muestra': enteros positivos al azar (control: lo "típico").

Cada objeto lleva el criterio (F1–F7) que pone a prueba y el ingrediente que lo separa de Collatz.
Los ingredientes posibles son: 'tres', 'signo', 'tamano', 'integralidad', 'largo_no_acotado'.
"""
from __future__ import annotations
from dataclasses import dataclass, field
import random

from .sistemas import (Sistema, SistemaAcarreo, COLLATZ, CINCO, orbita, ciclo_desde, ciclos_enteros)


@dataclass
class Objeto:
    nombre: str
    sistema: Sistema
    puntos: list
    tipo: str            # 'verdad' | 'contra' | 'muestra'
    frente: str          # 'ciclos' | 'divergencia' | 'ambos'
    criterio: str        # 'F1'..'F7'
    ingrediente: str     # qué lo separa de los enteros positivos de 3x+1
    nota: str = ""
    es_ciclo: bool = False


def _crt(r2: int, m2: int, r3: int, m3: int) -> int:
    return (r2 * m3 * pow(m3, -1, m2) + r3 * m2 * pow(m2, -1, m3)) % (m2 * m3)


def punto_mixto(R: int, j: int = 0) -> int:
    """j-ésimo entero positivo con n ≡ −1 (mod 2^(R+1)) y n ≡ 0 (mod 3^(R+1)) (`Mixed.ball_ge`)."""
    m2, m3 = 2 ** (R + 1), 3 ** (R + 1)
    n = _crt(m2 - 1, m2, 0, m3)
    return n + j * m2 * m3 if n > 0 else n + (j + 1) * m2 * m3


def sombras(c: int, K: int, cuantas: int = 3, semilla: int = 0) -> list[int]:
    """Enteros positivos n ≡ c (mod 2^K): siguen la palabra del ciclo negativo de c durante ~K pasos."""
    rnd = random.Random(semilla + K)
    return [c % (2 ** K) + (2 ** K) * rnd.randrange(1, 2 ** 8) for _ in range(cuantas)]


def construir(rapido: bool = False) -> list[Objeto]:
    objs: list[Objeto] = []

    # (a) 5x+1: ciclos (Syracuse: 1→3→1, 13→33→83→13, 17→43→27→17) y la órbita de 7 (crece; heurístico)
    for c in ciclos_enteros(CINCO, 60):
        if 1 in c:
            continue  # el ciclo de 1 es el "trivial" de 5x+1
        objs.append(Objeto(f"ciclo de 5x+1 por {min(c)}", CINCO, c, 'contra', 'ciclos', 'F1', 'tres',
                           "ciclo real de 5x+1", es_ciclo=True))
    objs.append(Objeto("órbita de 7 en 5x+1 (crece, ~0,32 bits/paso impar)", CINCO, orbita(CINCO, 7, 400),
                       'contra', 'divergencia', 'F1', 'tres',
                       "heurística: la órbita típica de 5x+1 diverge (log2 5 > 2)"))

    # (b) ciclos negativos de 3x+1 y sus sombras positivas
    for c0 in (-1, -5, -17):
        c = ciclo_desde(COLLATZ, c0)
        objs.append(Objeto(f"ciclo de {c0} (3x+1 en negativos)", COLLATZ, c, 'contra', 'ciclos', 'F2', 'signo',
                           "punto periódico 2-ádico negativo", es_ciclo=True))
    for c0 in (-1, -5, -17):
        for K in ((20, 40) if rapido else (20, 40, 64)):
            objs.append(Objeto(f"sombras de {c0} mod 2^{K}", COLLATZ, sombras(c0, K), 'verdad', 'ambos', 'F2',
                               'tamano', f"positivos ≡ {c0} (mod 2^{K}): localmente iguales al ciclo negativo"))

    # (c) ciclos racionales positivos de 3x+1 = ciclos enteros de 3x+d
    for d in (5, 7, 11, 13, 17, 19, 23, 25, 29, 31):
        sis = Sistema(3, d)
        for c in ciclos_enteros(sis, 200):
            if _gcd_min(c, d) != 1:
                continue
            objs.append(Objeto(f"ciclo de 3x+{d} por {min(c)} (= ciclo racional de 3x+1, x = m/{d})", sis, c,
                               'contra', 'ciclos', 'F6', 'integralidad', "ciclo racional positivo", es_ciclo=True))
    # F7: órbitas positivas (no cíclicas) de 3x+d, para argumentos de divergencia sin integralidad
    for d in (5, 7, 11):
        sis = Sistema(3, d)
        objs.append(Objeto(f"semillas de 3x+{d}", sis, [d * 1000 + 2 * i + 1 for i in range(20) if (2 * i + 1) % d],
                           'contra', 'divergencia', 'F7', 'integralidad',
                           "espejo: si P no usa la integralidad, vale igual acá"))

    # (d) puntos mixtos: −1 en ℤ₂ y 0 en ℤ₃ (Mixed.ball_ge, Mixed.no_bounded_descent)
    for R in ((2, 5, 10, 20) if rapido else (2, 5, 10, 20, 40)):
        objs.append(Objeto(f"puntos mixtos R = {R}", COLLATZ, [punto_mixto(R, j) for j in range(3)], 'verdad',
                           'ambos', 'F4', 'largo_no_acotado',
                           f"nada a distancia ≤ {R} (grafo no dirigido) es menor"))

    # (e) acarreos truncados: C_2 y C_4 tienen ciclos espurios; C_3 es más disipativo que ℤ
    for k, mins in ((2, (3, 15, 111, 535)), (4, (47,))):
        sis = SistemaAcarreo(k)
        for m in mins:
            c = ciclo_desde(sis, m)
            objs.append(Objeto(f"ciclo espurio de C_{k} por {min(c)}", sis, c, 'contra', 'ciclos', 'F2', 'tamano',
                               "mismo mapa 2-ádico (conjugado al shift), otros acarreos", es_ciclo=True))
    c3 = SistemaAcarreo(3)
    rnd = random.Random(3)
    objs.append(Objeto("órbitas de C_3 (control de acarreos)", c3, [rnd.getrandbits(40) | 1 for _ in range(30)],
                       'contra', 'divergencia', 'F2', 'tamano',
                       "C_3 no tiene ciclos espurios vistos y vive ~3,4 L: P debería distinguir ℤ de C_3 por el tamaño"))

    # control: muestra al azar de enteros positivos
    rnd = random.Random(1)
    objs.append(Objeto("muestra al azar (≤ 2^40)", COLLATZ, [rnd.randrange(3, 2 ** 40) for _ in range(300)],
                       'muestra', 'ambos', 'F3', '', "lo típico"))
    objs.append(Objeto("muestra al azar (≤ 2^12)", COLLATZ, list(range(3, 4096, 7)), 'muestra', 'ambos', 'F3', ''))
    return objs


def _gcd_min(c, d):
    from math import gcd
    return gcd(min(c), d)


def resumen(objs: list[Objeto]) -> str:
    lin = []
    for o in objs:
        lin.append(f"[{o.tipo:7s}] {o.criterio} {o.nombre} ({len(o.puntos)} puntos)")
    return "\n".join(lin)


if __name__ == "__main__":
    print(resumen(construir()))
