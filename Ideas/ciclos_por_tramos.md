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

## Ronda 19 (2026-12-04): el lema G3, probado — no hay 3-ciclos (con Laurent)
En Lean: `Collatz/ThreeCycle.lean`, `Collatz.ThreeCycle.no_three_cycle` (axiomas estándar + los de `native_decide` de
`K ≥ 190 537`; `g3` y `lp3` sólo los tres estándar).

**La identidad exacta.** Con `Xᵢ = nᵢ + 1`, `Pᵢ = 2^{kᵢ+lᵢ}`, `Rᵢ = 3^{kᵢ}`, `bᵢ = Pᵢ − 2^{kᵢ}`, cada racha da
`Pᵢ X_{i+1} = Rᵢ Xᵢ + bᵢ`, y alrededor del ciclo (`D = 2^{K+L} − 3^K`):
`X₁ D = R₂R₃ b₁ + R₃P₁ b₂ + P₁P₂ b₃`. Con `bᵢ ≤ Pᵢ` e integralidad `X₁ ≥ 2^{k₁}`:
`D/2^{K+L} ≤ 2^{−k₁}(1 + r₃ + r₃r₂)`, `rⱼ = Rⱼ/Pⱼ`, y lo mismo rotando. (Para m rachas: `Xᵢ·E/(1+E) = Σₛ b·∏ r`.)

**El paso que faltaba: un programa lineal.** En logaritmos, con `uⱼ = log₂ rⱼ ≤ (log₂3 − 1)kⱼ` y `Σu ≤ 0`
(porque `D > 0`), alguna racha cumple `kᵢ − max(0, u_{i−1}, u_{i−1} + u_{i−2}) ≥ αK`. El óptimo es α₃ ≈ 0,196
(0,194 con la cota cómoda 0,6 en lugar de log₂3 − 1); en Lean, `lp3` con α = 3/16 y `linarith` en 27 casos. La
fuerza bruta exacta (`scripts/g3_brute.py`, K ≤ 45, con lᵢ ≥ 1) da exponentes 0,22–0,24 que bajan hacia 0,196.
Clave: usar `max(0, u, u+u')` (monótono en los u) y no reemplazar `u_{i−1}+u_{i−2}` por `−uᵢ` (con eso el LP da 0).

**Cierre.** `D/2^{K+L} ≤ 3·2^{−3K/16}`, así que `Λ ≤ 6·2^{−3K/16}`; Laurent da `Λ ≥ e^{−28M²}` con `28M² < K/8 − 1`
(`key_real`) y `(3/16) log 2 > 1/8`. Contradicción para `K ≥ 190 537`.

**Por qué el sondeo de la ronda 18 no lo veía:** buscaba ciclos racionales con integralidad débil (que son pocos y
chicos); la cota buena sale de mirar la peor racha *según el LP*, no el Λ máximo de los patrones.

**m general** (`scripts/g3_lp.py`): α₂ ≈ 0,387, α₃ ≈ 0,196, α₄ ≈ 0,110, α₅ ≈ 0,065, α₆ ≈ 0,039 (≈ ×0,58 por racha).
Con Laurent y `K ≥ 190 537` hace falta α > 0,085: alcanza para **m = 4** (falta escribirlo: 256 casos y una variante de
`key_real` con α = 1/10), no para m ≥ 5 sin subir K. Literatura: Simons–de Weger (2005) m ≤ 68, Hercher (2023) m ≤ 91,
con Baker + reducción de retículos + cómputo; lo nuestro es una prueba elemental y formal de m = 3 (y m = 4 al alcance).

## Laurent verificado en la fuente (2026-12-11): el umbral baja a 0,036
Leímos el paper (Acta Arith. 133 (2008), 325–348, descarga libre del editor; copia sólo local). Corolario 2 (α₁, α₂,
log α₁, log α₂ reales positivos): `log|Λ| ≥ −C₂(m) D⁴ (max{log b' + 0,38, m/D, 1})² log A₁ log A₂` para cada par de la
Tabla 1 (`C₂(10) = 25,2`, `C₂(12) = 23,4`, …, `C₂(30) = 17,9`). Las dos citas de segunda mano eran correctas y
`LaurentBound` es más débil (piso 20 en lugar de 10, constante 28 en lugar de 25,2·log 3 ≈ 27,7, `2u₁` en lugar de `b'`).
**Consecuencia:** con α₁ = 3, α₂ = 2 (D = 1, log A₁ = log 3, log A₂ = 1), `b' = u₂ + u₁/log 3 ≤ 2,83 K` y el par
`m = 12`, el umbral para `K ≥ 190 537` es α > **0,0359** (antes 0,0848). Con los exponentes del LP
(α₅ = 0,0650, α₆ = 0,0394, α₇ = 0,0243) alcanzan **m = 5 y m = 6** (m = 6 con un margen del 10 %); m = 7 pediría
K ≳ 300 000. Costo en Lean: 4⁴ = 256, 5⁵ = 3125 y 6⁶ = 46 656 ramas del LP; hay que generar certificados
(combinaciones lineales explícitas) en lugar de `linarith` a ciegas, y enunciar la hipótesis como el Corolario 2 literal.
**Hipótesis literal en Lean** (`Collatz/LaurentCor.lean`): `Cor2 m C` es el Corolario 2 para α₁ = 3, α₂ = 2 con los `Aᵢ`
mínimos (`log A₂ = 1`, `log A₁ = log 3`), en la forma `|Λ| ≥ exp(…)`; `Cor2Table` es la Tabla 1 entera.
`laurentBound_of_cor2 : Cor2 10 25.2 → LaurentBound` (axiomas estándar; usa `log 3 ≤ 1,6 log 2` y `25,2·1,11 < 28`), así que
1-, 2- y 3-ciclos valen bajo la hipótesis literal. Lo nuevo (m = 4, 5, 6) se enuncia directo con `Cor2 12 23.4`.

