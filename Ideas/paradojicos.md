# Ronda 17: bloques paradójicos de Rozier–Terracol (2026-12-03)

Sobreviviente 1 del filtro de ideas (`Ideas/filtro_ideas.md`, A13). Mapa acelerado T(y) = y/2, (3y+1)/2.
Un bloque (n, k) con j impares es **paradójico** si 3^j < 2^k pero T^k(n) ≥ n (Rozier–Terracol, Discrete Math. 349
(2026) 115167, arXiv:2502.00948).

## 1. Dos caracterizaciones

Sea w la palabra de los primeros k pasos de n, T^k(n) = (3^j n + s_w)/2^k, D = 2^k − 3^j > 0.

- **Semigrupo.** El bloque es paradójico sii s_w = n·D + 2^k·t con t = T^k(n) − n ≥ 0. Si t = 0, es un ciclo.
  Equivale a la de la ronda 16: n ≤ x_w = s_w/D y n ≡ x_w (mod 2^k).
- **Sándwich por bloques** (Eliahou aplicado a un bloque en vez de a un ciclo). Se cumple
  T^k(n)/n = (3^j/2^k)·∏(1 + 1/(3yᵢ)), donde los yᵢ son los valores impares del bloque. Si el bloque es paradójico,
  el producto es ≥ 2^δ con δ = k − j·log₂3. Por lo tanto **algún yᵢ impar es ≤ C_{jk} = 1/(3(2^{δ/j} − 1)) ≈ j/(3δ ln 2)**.
  Además el final del bloque cae más adelante en la órbita de ese yᵢ, así que n ≤ T^k(n) ≤ máx(órbita de yᵢ).

**En Lean** (`Collatz/Paradoxical.lean`, sólo axiomas estándar):
- `two_pow_mul_le`: si todo impar del bloque es ≥ Y, entonces 2^k · Y^j · T^k(n) ≤ (3Y+1)^j · n.
- `exists_small_of_paradoxical`: si n ≤ T^k(n), 0 < n y (3Y+1)^j < 2^k Y^j, entonces hay un i < k con T^i(n) impar,
  T^i(n) < Y y n ≤ T^(k−i)(T^i(n)).

Es elemental, y casi seguro está implícito en la literatura: es el argumento de Eliahou (1993) y del "coeficiente de
parada" de Terras. No lo vimos enunciado así en Rozier–Terracol, pero no leímos la prueba completa.

## 2. Clasificación completa para j ≤ 970

Consecuencia: si todo impar y < Y₀ tiene órbita acotada por B, entonces todo paradójico de un tipo con C_{jk} < Y₀
tiene n ≤ B. Basta la fuerza bruta sobre n ≤ B.

`scripts/paradoxical_all.c` recorre todos los n ≤ N, sigue cada órbita hasta 1 y registra cada k paradójico.
- N = 10⁸, 13 s: **593 bloques**, el mismo número que reportan Rozier–Terracol. Ninguno viola el sándwich.
- N = 1,4·10⁹, 3,5 min: **los mismos 593.** Los récords de excursión dan que todo y < 159 487 tiene órbita ≤ 1,4·10⁹.
- El primer tipo con C_{jk} ≥ 159 487 es (971, 1539), con C ≈ 330 749. Lo calcula `mpmath` con 50 dígitos; para j fijo,
  C es máximo en el menor k.

> **Todo bloque paradójico con j ≤ 970 impares, de cualquier largo, es uno de los 593.** Están en 7 tipos:
> (5,8): 5; (17,27): 50; (29,46): 231; (34,54): 2; (41,65): 244; (46,73): 56; (58,92): 5. Todos tienen n ≤ 4614 y k ≤ 92.

Es un cómputo, no Lean. La parte lógica (el sándwich) sí está en Lean.

## 3. Son el fenómeno del 27

Los menores impares de los bloques son todos ≤ 103 (31, 47, 91, 103, 71, …), muy por debajo de C_{jk}.
**588 de los 593 pasan por el tramo 27 → 41 → 31 → 47 → … → 103 de la órbita de 27.** Los 5 restantes son el tipo
(5, 8), alrededor de 7 (n = 7, 9, 18, 19, 25). El máximo n = 4614 está pegado al máximo de la órbita de 27 (4616).

Un bloque paradójico es una órbita que pasa mucho tiempo en valores chicos (donde el +1 pesa) con proporción de impares
casi log₃2, y termina arriba. Entre los números chicos, sólo la órbita de 27 (y en miniatura la de 7) hace eso.

**El modelo de residuo uniforme falla por tipo.** E = Σ_w s_w/(D·2^k) predice 37 para (29,46) y hay 231; predice 85
para (41,65) y hay 244; predice 13 para (34,54) y hay 2 (`scripts/paradoxical_exact.py`, que además valida la
caracterización por semigrupo con ramificación y poda). Los conteos no son "aritmética de D": son la geometría de unas
pocas órbitas chicas.

## 4. Dónde queda la finitud

Sea "F" el enunciado "hay finitos bloques paradójicos" (Rozier–Terracol, heurística).
- **F ⇒ no hay ciclos no triviales.** Un ciclo positivo de período k da un paradójico en cada múltiplo de k.
- **Collatz + σ∞(m) = O(log m) + B(Y) ≤ Y^c ⇒ F.** Acá σ∞ es el tiempo total hasta 1 y B(Y) la máxima excursión de los
  y ≤ Y. La prueba: el bloque contiene un impar y < C_{jk}, con C_{jk} ≤ j·k^{13,3} por Rhin (vale cualquier medida de
  irracionalidad efectiva). Entonces n ≤ B(C_{jk}), y como T^k(n) ≥ n ≥ 3 el bloque termina antes de llegar a 1, así que
  k < σ∞(n) = O(log B(C)) = O(log k). Eso deja finitos tipos, y cada tipo tiene finitos n.

F queda **entre** "no hay ciclos" y "Collatz con tiempos y excursiones polinomiales". El sándwich muestra que no aporta
un mecanismo nuevo: cuenta visitas a números chicos, y para un tipo largo (C_{jk} enorme) la pregunta es exactamente la
de los ciclos con la barrera de Dirichlet (la ventana de C crece con j/δ, igual que la de n_min en un ciclo).

## Estado: cerrada

El sobreviviente 1 no abre una vía. Lo que deja:
1. El sándwich por bloques en Lean (`Paradoxical.exists_small_of_paradoxical`).
2. La clasificación completa de los paradójicos con j ≤ 970, de cualquier largo. Rozier–Terracol enumeran por largo; no
   vimos que digan "son todos".
3. Una explicación estructural: los 593 son la órbita de 27.
4. La ubicación de F entre "no hay ciclos" y "Collatz con cotas polinomiales".

Extender la clasificación al tipo (971, 1539) pide órbitas de y < 330 749, o sea N ≈ 10¹⁰ (~30 min en C). No aporta
nada conceptual.
