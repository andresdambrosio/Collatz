"""Sistemas dinámicos sobre los que se prueba una idea.

Todos usan el mapa **acelerado** T(n) = n/2 si n es par, (a·n + d)/2 si n es impar (como `Collatz.T` de Forge),
salvo los `C_k` (acarreos truncados, ronda 6/13), que usan el sumador de `scripts/c3_fast.py`.

Convención clave (ronda 15, `Ideas/anfitrion.md`): un ciclo entero de 3x+d es un ciclo racional positivo de 3x+1
con x = m/d. Por eso cada sistema sabe dar, para un estado entero m, el "punto de 3x+1" que representa:
`tamano(m)` (su valor real) y `residuo(m, M)` (su clase 2-ádica, m·d⁻¹ mod M). Una idea que sólo mire
residuos y tamaños de esos puntos no puede distinguir un 3x+d de un 3x+1.
"""
from __future__ import annotations
from fractions import Fraction
import math


class Sistema:
    """Mapa afín acelerado n ↦ n/2 (par), (a·n + d)/2 (impar), sobre ℤ (incluye negativos).

    a: multiplicador (3 para Collatz, 5 para 5x+1); d: término independiente (impar).
    Para a = 3 y d ≠ 1 el estado entero m representa el punto racional m/d de 3x+1.
    """

    def __init__(self, a: int = 3, d: int = 1, nombre: str | None = None):
        assert a % 2 == 1 and d % 2 == 1
        self.a, self.d = a, d
        self.nombre = nombre or f"{a}x{'+' if d > 0 else '-'}{abs(d)}"
        self.acarreo = None  # sin truncar: aritmética entera real

    def paso(self, n: int) -> int:
        return n // 2 if n % 2 == 0 else (self.a * n + self.d) // 2

    def tamano(self, n: int) -> float:
        """Valor real del punto de 3x+1 (o ax+1) que representa el estado n."""
        return n / self.d

    def residuo(self, n: int, M: int) -> int:
        """Clase 2-ádica del punto x = n/d, módulo M (potencia de 2)."""
        return (n * pow(self.d, -1, M)) % M

    def es_collatz(self) -> bool:
        return self.a == 3 and self.d == 1 and self.acarreo is None

    def __repr__(self):
        return self.nombre


def _suma_truncada(a: int, b: int, k: int, cin: int = 1) -> int:
    """Copia de `add_fast` de scripts/c3_fast.py: suma con acarreos que mueren tras k posiciones."""
    if k == 0:
        return a ^ b ^ cin
    G, P = a & b, a ^ b
    c = (G << 1) | cin
    tot = c
    for _ in range(k - 1):
        c = (P & c) << 1
        tot |= c
    return P ^ tot


class SistemaAcarreo(Sistema):
    """C_k: (n + 2n + 1)/2 con acarreos de vida ≤ k (ronda 6). Sólo para n ≥ 0.

    Es una biyección de ℤ₂ conjugada al shift, igual que Collatz: localmente (2-ádicamente) se ve igual.
    Lo único que cambia es el tamaño real (los acarreos largos). C_2 y C_4 tienen ciclos espurios.
    """

    def __init__(self, k: int):
        super().__init__(3, 1, nombre=f"C_{k}")
        self.acarreo = k

    def paso(self, n: int) -> int:
        if n % 2 == 0:
            return n >> 1
        return _suma_truncada(n, n << 1, self.acarreo) >> 1


COLLATZ = Sistema(3, 1, "3x+1")
CINCO = Sistema(5, 1, "5x+1")


def orbita(sis: Sistema, n: int, largo: int) -> list[int]:
    """Los primeros `largo` + 1 estados de la órbita de n (incluido n)."""
    out = [n]
    for _ in range(largo):
        n = sis.paso(n)
        out.append(n)
    return out


def ciclo_desde(sis: Sistema, n: int, pasos: int = 20000, tope_bits: int = 400) -> list[int] | None:
    """Si la órbita de n cae en un ciclo, lo devuelve (empezando por su mínimo en valor absoluto)."""
    vistos = set()
    for _ in range(pasos):
        if n in vistos:
            c = [n]
            x = sis.paso(n)
            while x != n:
                c.append(x)
                x = sis.paso(x)
            i = min(range(len(c)), key=lambda j: abs(c[j]))
            return c[i:] + c[:i]
        if abs(n).bit_length() > tope_bits:
            return None
        vistos.add(n)
        n = sis.paso(n)
    return None


def ciclos_enteros(sis: Sistema, hasta: int, signo: int = 1) -> list[list[int]]:
    """Ciclos distintos alcanzados desde 1..hasta (o −1..−hasta), sin el trivial de 3x+1."""
    vistos, out = set(), []
    for n0 in range(1, hasta):
        c = ciclo_desde(sis, signo * n0)
        if c is None:
            continue
        clave = min(c)
        if clave in vistos:
            continue
        vistos.add(clave)
        out.append(c)
    return out


# ---- palabras de paridad y ciclos racionales ---------------------------------------------------------------

def palabra(sis: Sistema, ciclo: list[int]) -> list[int]:
    """Palabra de paridades (1 = impar) del ciclo, en el mapa acelerado."""
    return [n % 2 for n in ciclo]


def ciclo_racional(par: list[int]) -> list[Fraction]:
    """Punto periódico racional de 3x+1 con palabra de paridades `par` (mapa acelerado).

    x = S / (2^A − 3^k) con A = largo, k = número de unos. Es positivo sii 2^A > 3^k (Böhm–Sontacchi).
    Devuelve la órbita completa (largo A) como fracciones.
    """
    # T^A(x) = (3^k x + S)/2^A, componiendo los pasos afines
    num, cte, den = 1, 0, 1  # T^j(x) = (num·x + cte)/den
    for p in par:
        if p:
            num, cte = 3 * num, 3 * cte + den
        den *= 2
    x = Fraction(cte, den - num)  # punto fijo: x = (num x + cte)/den
    out = [x]
    for p in par[:-1]:
        x = (3 * x + 1) / 2 if p else x / 2
        out.append(x)
    return out


def es_balanceada(par: list[int]) -> bool:
    """Palabra circular balanceada (Sturmiana/Christoffel): todo par de factores circulares del mismo largo
    difiere en a lo sumo 1 en la cantidad de unos."""
    L = len(par)
    w = par + par
    for m in range(1, L):
        cuentas = {sum(w[i:i + m]) for i in range(L)}
        if max(cuentas) - min(cuentas) > 1:
            return False
    return True


def log2(x: float) -> float:
    return math.log2(x)
