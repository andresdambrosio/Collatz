# Ciclos por tramos: de los 2-ciclos a los m-ciclos (2026-12-04)

Sale de la prueba de `Collatz/TwoCycle.lean`. Mapa acelerado T. Un ciclo con m tramos impares de largos
k₁, …, k_m que arrancan en n₁, …, n_m (y tramos pares l₁, …, l_m); K = Σkᵢ, L = Σlᵢ, E = 2^{K+L}/3^K − 1 > 0.

## Tres hechos (los tres chequeados en 138 ciclos de 3x+d, d ≤ 80: `scripts/mcycle_runs_check.py`)

1. **Identidad por tramos** (exacta). Un tramo impar de largo k que arranca en n multiplica ∏(1 + 1/(3x)) por
   1 + (1 − (2/3)^k)/n, porque los impares del tramo son 3^t 2^{k−t} h − 1 y el producto telescopa. Entonces
   1 + E = ∏ᵢ (1 + aᵢ/nᵢ), con aᵢ = 1 − (2/3)^{kᵢ}.
2. **Integralidad.** 2^{kᵢ} | nᵢ + 1, así que nᵢ ≥ 2^{kᵢ} − 1. (En 3x+d: nᵢ ≥ 2^{kᵢ} − d. Es el único lugar donde
   entra que d = 1.)
3. **Todo impar es grande respecto de 1/E.** x·D = S ≥ 3^K − 2^K (la suma de la ecuación del ciclo), o sea
   x·E ≥ 1 − (2/3)^K.

## La cota

Sea j el tramo más corto y C = ∏_{i≠j}(1 + 1/(2^{kᵢ} − 1)) − 1 ≈ Σ_{i≠j} 2^{−kᵢ}. Usando (3) en el tramo j y (2) en los
demás: E · (1 − a_j(1 + C)/(1 − (2/3)^K)) ≤ C. Si el factor es positivo, E ≲ C·(3/2)^{k_j} ≤ (m−1)(3/4)^{k_*}, con
k_* el segundo tramo más corto.

- **m = 2:** con la cota (2) para el tramo largo y la versión exacta de (3) para el corto (n₁ ≥ 1/E), da
  E ≲ (3/4)^{K/2}. Con Rhin y K ≥ 15 601 eso no tiene solución: no hay 2-ciclos (**en Lean**, `TwoCycle.no_two_cycle`).
- **m general, en Lean** (`Collatz/RunCycle.lean`): la identidad por tramos (`prod_eq`), la ecuación de la órbita con
  S ≥ 3^K − 2^K (`cycle_eq`) y el **criterio** `criterion`: todo ciclo con tramos (k₁,l₁)::rs cumple
  (K+L)^{−14}·(1 − a·B/(1 − (2/3)^K)) ≤ B − 1, con a = 1 − (2/3)^{k₁} y B = ∏_{rs} 2^k/(2^k − 1). Condicional a Rhin.
- **Consecuencia (en papel, a partir del criterio):** con Rhin (E ≥ Λ ≥ (K+L)^{−13,3}) sale que **todo ciclo no trivial tiene al menos dos
  tramos impares de largo ≲ log_{4/3}(2(m−1)(2K)^{14}) ≈ 48,7 ln(2K) + 3,5 ln(2m)**. Es una restricción estructural
  verdadera, pero débil: los ciclos hipotéticos de largo ~10⁵ tendrían casi todos sus tramos de largo 1 o 2.

## Por qué no alcanza para ciclos en general

Con tres o más tramos, el producto ∏(1 + aᵢ/nᵢ) puede repartirse entre varios tramos cortos con arranques chicos
(≈ 1/E), y ninguna de las tres cotas lo impide. Es la misma pared de la barrera de Dirichlet (`docs/prior_art_global.md`
§1): hace falta la aritmética de S mod D, no sólo tamaños. La cota (2) sí usa integralidad, por eso los 1- y 2-ciclos
caen, pero sólo controla tramos largos. Simons–de Weger (m ≤ 68) y Hercher (m ≤ 91) usan formas lineales en
logaritmos más reducción de retículos para m chico; no se ve cómo sacar todo m de acá.

## Estado

Los 2-ciclos quedaron en Lean (condicional a Rhin). El criterio para m-ciclos está en Lean (`RunCycle.criterion`); la consecuencia
"dos tramos cortos" se lee de él a mano. No abre una vía a "no hay ciclos".

## Ronda 18 (2026-12-04): m ≥ 3, sondeo
- 1- y 2-ciclos ahora salen con Laurent (2008), sin umbral (`Collatz/LaurentCycles.lean`, ver `Ideas/steiner.md`).
- Para `m = 3` no hay análogo de `key_ineq`. Con el criterio "dos tramos cortos" y Laurent, "corto" pasa a ser
  `≲ 11 200 / log(4/3) ≈ 38 900`, y con `K ≥ 190 537` dos tramos cortos más uno largo no dan contradicción.
- Sondeo numérico (`scripts/mcycle_weak_integrality.py`): ciclos racionales de 3 tramos con la integralidad débil
  `nᵢ ≥ 2^{kᵢ} − 1` en los tres arranques y `L ≤ L_min + 3`. Hay patrones que la cumplen sólo para `K = 3, 5, 6, 8, 10, 17`
  (Λ máximo ≈ 2^{−0,27K}) y **ninguno** para `18 ≤ K ≤ 40`. Sugiere que la integralidad débil fuerza Λ exponencialmente
  chico también con tres tramos (lo que, con Laurent y `K ≥ 190 537`, cerraría `m = 3`), pero no hay prueba. Falta el
  "lema G3": `Λ ≤ C·2^{−αK}` con `α > 0,085` para todo 3-ciclo. Queda abierto.
