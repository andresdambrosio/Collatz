# Idea: Teorema de Steiner (no hay 1-ciclos no triviales)

**Estado:** formalizada (condicional a una cota de la literatura, como hipótesis explícita)
**Frente:** ciclos

## Enunciado
Con el mapa acelerado `T` (`n/2` si par, `(3n+1)/2` si impar), un **1-ciclo** es un ciclo formado por
una racha de `k ≥ 1` pasos impares seguida de una racha de `l ≥ 1` pasos pares ("circuito que es ciclo",
Davison 1976). Steiner (1977): el único 1-ciclo en los positivos es `1 → 2 → 1` (`k = l = 1`).

## Prueba (lo que está en `Collatz/Steiner.lean`)
1. Racha impar: `x` impar ⇒ `T x + 1 = 3(x+1)/2`, luego `2^k (T^k n + 1) = 3^k (n+1)` (`odd_run`).
2. Racha par: `2^l · T^(k+l) n = T^k n` (`even_run`).
3. Coprimalidad de `2^k` y `3^k`: `n + 1 = 2^k h` y `(2^(k+l) − 3^k) h = 2^l − 1`
   (ecuación de Davison, `davison`), de donde `3^k < 2^(k+l) < 3^k + 2^l` (`diophantine`) y `l ≤ k`.
4. `Λ = (k+l) log 2 − k log 3` cumple `0 < Λ` y `Λ (2^k − 1) < 1` (`lambda_bounds`, vía `log x ≤ x − 1`).
5. **Hipótesis** `RhinBound H₀`: `|u₁ log 2 − u₂ log 3| ≥ u₁^(−13.3)` si `0 ≤ u₂ ≤ u₁`, `u₁ ≥ H₀`.
   Con `u₁ = k+l ≤ 2k`: `2^k − 1 < (2k)^14`, imposible para `k ≥ 109` (`poly_lt_pow`, por inducción).
6. Caso finito `k ≤ 240`, `l ≤ k`: la única solución de `3^k < 2^(k+l) < 3^k + 2^l` es `(1,1)`
   (`finite_check`, `decide +kernel`, ~2 s y ~1 GB).

Teoremas:
- `no_one_cycle (hH : H₀ ≤ 241) (hR : RhinBound H₀) : IsOneCycle n k l → n = 1 ∧ k = 1 ∧ l = 1`.
- `no_one_cycle_of_small` (**incondicional**): lo mismo si `k ≤ 240`.
- `isOneCycle_one`: el ciclo trivial sí es un 1-ciclo.

`#print axioms`: sólo `propext`, `Classical.choice`, `Quot.sound`.

## Qué es hipótesis y qué está probado
- Probado: toda la reducción elemental (pasos 1–4), la cota `k ≤ 108` a partir de la hipótesis, y el caso
  finito.
- Hipótesis: la cota de Rhin (método de Baker / aproximantes de Padé). No hay argumento elemental conocido:
  excluir `3^k < 2^(k+l) < 3^k + 2^l` para todo `k` equivale a una medida de irracionalidad efectiva de
  `log₂ 3`, y la aproximación por fracciones continuas sola no alcanza (el error es exponencial en `k`).
- Umbral `H₀`: Simons–de Weger aplican la Proposición de la p. 160 de Rhin con `u₀ = 0`, `H = K + L`;
  no consultamos el original y no sabemos el umbral exacto de `H` que pide Rhin (con `H = 1` el enunciado es
  falso), así que lo dejamos como parámetro. Cualquier `H₀ ≤ 241` sirve. Chequeo numérico: con `H₀ = 2`,
  `min |u₁ log 2 − u₂ log 3| · u₁^13.3 ≈ 2901` para `u₁ < 20000` (en `u₁ = 2`).

## Literatura
- R. P. Steiner, *A Theorem on the Syracuse Problem*, Proc. 7th Manitoba Conf. on Numerical Math. (1977),
  Congressus Numerantium XX (1978), 553–559. Usa Baker (cotas para dos logaritmos) + fracciones continuas.
- J. L. Davison, *Some comments on an iteration problem*, Proc. 6th Manitoba Conf. (1976): la ecuación
  `(2^(k+l) − 3^k) h = 2^l − 1`.
- G. Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, Progress in Math. 71 (1987), 155–164.
- J. Simons, B. de Weger, *Theoretical and computational bounds for m-cycles of the 3n+1 problem*,
  Acta Arith. 117 (2005), 51–70 (§1.4 resume a Steiner; Lema 12: `Λ > e^(−13.3(0.46057 + log K))`).
- J. Simons, *On the nonexistence of 2-cycles for the 3x+1 problem*, Math. Comp. 74 (2005), 1565–1572.
- O. Rozier (1990) da una prueba más corta con `|log 3/log 2 − p/q| > q^(−15)` (Waldschmidt).
- Lagarias, bibliografía anotada (arXiv:math/0309224), entradas Davison, Steiner, Rozier.

## Próximos pasos posibles
- 2-ciclos (Simons 2005) y m-ciclos (Simons–de Weger) con la misma hipótesis más la verificación de
  descenso hasta `81 788 928` (`cb_descendsBelow`).

## Ronda 18 (2026-12-04): sin umbral, con Laurent (2008)
`Collatz/LaurentCycles.lean` (namespace `Collatz.Laurent`) cambia la hipótesis. En vez de Rhin (umbral no verificado), usa
una cota de **Laurent (2008)** para dos logaritmos, que vale para todo `H`:
`|u₁ log 2 − u₂ log 3| ≥ exp(−28 · max(log(2u₁) + 0,38, 20)²)` si `1 ≤ u₂ ≤ u₁` (`LaurentBound`). Es mucho más débil
que Rhin (no es una potencia de `u₁`). Alcanza porque los ciclos ya son largos: `K ≥ 190 537`
(`syracuse_cycle_length_ge_190537`, con `native_decide`). Con esa cota, `exp(28·M²) + 1 ≤ 2^K` y
`3^K (exp(28·M²) + 1)² < 4^K` (`exp_bounds`, prueba con `√K` y `log x ≤ x − 1`).
- `Collatz.Laurent.no_one_cycle`: no hay 1-ciclos no triviales.
- `Collatz.Laurent.no_two_cycle`: no hay 2-ciclos (reusa las cotas de `TwoCycle.core` sin Rhin: `core_bounds`).
- Axiomas: los tres estándar más los de `native_decide` de `CycleBound34`.

**Fidelidad de la cita.** No leímos el paper de Laurent. Lo citamos por dos fuentes secundarias que lo transcriben
con constantes distintas: Corolario 2 (`max{log b' + 0,38, 10/D}`, arXiv:2002.11366, Prop. 2.1) y Corolario 1
(`max{log b' + 0,21, 20/D, 1}`, Hajdu–Tijdeman, arXiv:2408.04982, Lema 3.1), las dos con `25,2 D⁴ … log A₁ log A₂`.
Con `α = 2, 3`, `D = 1`, `log A = 1, log 3`, `b' ≤ 2u₁`, las dos implican `LaurentBound` (que toma el peor caso de cada
término). Con el piso `10` alcanzaría la cota del kernel (`K ≥ 15 601`); con el piso `20` hace falta `K ≥ 190 537`.
