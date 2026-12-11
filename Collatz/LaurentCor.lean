import Collatz.ThreeCycle

/-!
# La cota de Laurent (2008), enunciada al pie de la letra

M. Laurent, *Linear forms in two logarithms and interpolation determinants II*, Acta Arith. **133** (2008), 325–348,
§1, p. 328 (verificado en el PDF del editor el 2026-12-11). Notación del paper: `Λ = b₂ log α₂ − b₁ log α₁` con
`b₁, b₂` enteros positivos, `|α₁|, |α₂| ≥ 1`, `D = [ℚ(α₁,α₂):ℚ]/[ℝ(α₁,α₂):ℝ]`,
`b' = b₁/(D log A₂) + b₂/(D log A₁)` con `A₁, A₂ > 1` reales tales que `log Aᵢ ≥ max{h(αᵢ), |log αᵢ|/D, 1/D}`.

**Corolario 2.** Si `α₁, α₂` son multiplicativamente independientes y `α₁, α₂, log α₁, log α₂` son reales positivos,
`log |Λ| ≥ −C₂ D⁴ (max{log b' + 0,38, m/D, 1})² log A₁ log A₂` para cada par `(m, C₂(m))` de la Tabla 1.

## Especialización
`α₁ = 3`, `α₂ = 2` (multiplicativamente independientes, reales, logaritmos positivos, `|αᵢ| ≥ 1`), `D = 1` (ambos en
`ℚ ⊆ ℝ`), `h(2) = log 2`, `h(3) = log 3`. Elegimos los `Aᵢ` mínimos que permite el paper: `log A₂ = max{log 2, log 2, 1}
= 1` y `log A₁ = max{log 3, log 3, 1} = log 3` (porque `log 3 > 1`). Escribimos `|Λ| ≥ exp(…)` en lugar de
`log |Λ| ≥ …`: es lo mismo para `Λ ≠ 0` (Laurent lo da por sentado: la independencia lo garantiza), y así la hipótesis
no queda vacía en `Λ = 0` (en Lean `Real.log 0 = 0`).

Es un resultado de la literatura (método de Baker), **no** demostrado aquí: entra como hipótesis explícita.
Lo único que se prueba en este archivo es que esta hipótesis implica `Collatz.Laurent.LaurentBound` (la forma
debilitada que usan `LaurentCycles` y `ThreeCycle`), y por lo tanto los teoremas de 1-, 2- y 3-ciclos.
-/

namespace Collatz.LaurentCor

open Collatz.Laurent

/-- `b' = b₁/(D log A₂) + b₂/(D log A₁)` con `D = 1`, `log A₂ = 1`, `log A₁ = log 3`. -/
noncomputable def bprime (b₁ b₂ : ℕ) : ℝ := (b₁ : ℝ) / 1 + (b₂ : ℝ) / Real.log 3

/-- **Corolario 2 de Laurent (2008)** para `α₁ = 3`, `α₂ = 2`, con el par `(m, C)`:
`|b₂ log 2 − b₁ log 3| ≥ exp(−C · D⁴ · (max{log b' + 0,38, m/D, 1})² · log A₁ · log A₂)`, `D = 1`. -/
def Cor2 (m C : ℝ) : Prop :=
  ∀ b₁ b₂ : ℕ, 1 ≤ b₁ → 1 ≤ b₂ →
    Real.exp (-(C * 1 ^ 4 * (max (max (Real.log (bprime b₁ b₂) + 0.38) (m / 1)) 1) ^ 2 * Real.log 3 * 1)) ≤
      |(b₂ : ℝ) * Real.log 2 - (b₁ : ℝ) * Real.log 3|

/-- La Tabla 1 entera (columna `C₂`): el enunciado completo del Corolario 2 para `α₁ = 3`, `α₂ = 2`. -/
def Cor2Table : Prop :=
  Cor2 10 25.2 ∧ Cor2 12 23.4 ∧ Cor2 14 22.1 ∧ Cor2 16 21.1 ∧ Cor2 18 20.3 ∧ Cor2 20 19.7 ∧
    Cor2 22 19.2 ∧ Cor2 24 18.8 ∧ Cor2 26 18.4 ∧ Cor2 28 18.1 ∧ Cor2 30 17.9

lemma one_le_log_three : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

lemma log_three_lt : Real.log 3 < 1.11 := by
  have h := Collatz.ThreeCycle.log_three_halves
  have h2 := Real.log_two_lt_d9
  linarith

/-- El par `(10, 25,2)` del Corolario 2 implica la forma debilitada `LaurentBound`. -/
theorem laurentBound_of_cor2 (h : Cor2 10 25.2) : LaurentBound := by
  intro u₁ u₂ hu₂ hu
  have hu₁ : 1 ≤ u₁ := le_trans hu₂ hu
  have hb := h u₂ u₁ hu₂ hu₁
  refine le_trans ?_ hb
  apply Real.exp_le_exp.mpr
  set M := max (max (Real.log (bprime u₂ u₁) + 0.38) ((10 : ℝ) / 1)) 1 with hM
  have hl3 := one_le_log_three
  have hl3' := log_three_lt
  have hU1 : (1 : ℝ) ≤ u₁ := by exact_mod_cast hu₁
  have hU2 : (1 : ℝ) ≤ u₂ := by exact_mod_cast hu₂
  have hU : (u₂ : ℝ) ≤ u₁ := by exact_mod_cast hu
  -- 0 < b' ≤ 2 u₁
  have hdiv : (u₁ : ℝ) / Real.log 3 ≤ u₁ := div_le_self (by linarith) hl3
  have hbpos : 0 < bprime u₂ u₁ := by
    unfold bprime; have : 0 ≤ (u₁ : ℝ) / Real.log 3 := by positivity
    linarith
  have hble : bprime u₂ u₁ ≤ 2 * u₁ := by unfold bprime; linarith
  have hlog : Real.log (bprime u₂ u₁) ≤ Real.log (2 * u₁) := Real.log_le_log hbpos hble
  -- M ≤ lmax u₁
  have hL20 : (20 : ℝ) ≤ lmax u₁ := le_max_right _ _
  have hLa : Real.log (2 * u₁) + 0.38 ≤ lmax u₁ := le_max_left _ _
  have hM0 : 1 ≤ M := le_max_right _ _
  have hML : M ≤ lmax u₁ := by
    refine max_le (max_le (by linarith) (by norm_num; linarith)) (by linarith)
  have hsq : M ^ 2 ≤ lmax u₁ ^ 2 := pow_le_pow_left₀ (by linarith) hML 2
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg _
  nlinarith

/-- **Sin 1-ciclos no triviales**, condicional al Corolario 2 de Laurent tal cual (par `m = 10`). -/
theorem no_one_cycle (h : Cor2 10 25.2) {n k l : ℕ} (H : Steiner.IsOneCycle n k l) :
    n = 1 ∧ k = 1 ∧ l = 1 :=
  Collatz.Laurent.no_one_cycle (laurentBound_of_cor2 h) H

/-- **Sin 2-ciclos**, condicional al Corolario 2 de Laurent tal cual (par `m = 10`). -/
theorem no_two_cycle (h : Cor2 10 25.2) {n k₁ l₁ k₂ l₂ : ℕ}
    (H : Collatz.TwoCycle.IsTwoCycle n k₁ l₁ k₂ l₂) (hne : n ≠ 1) : False :=
  Collatz.Laurent.no_two_cycle (laurentBound_of_cor2 h) H hne

/-- **Sin 3-ciclos**, condicional al Corolario 2 de Laurent tal cual (par `m = 10`). -/
theorem no_three_cycle (h : Cor2 10 25.2) {n k₁ l₁ k₂ l₂ k₃ l₃ : ℕ}
    (H : Collatz.ThreeCycle.IsThreeCycle n k₁ l₁ k₂ l₂ k₃ l₃) (hne : n ≠ 1) : False :=
  Collatz.ThreeCycle.no_three_cycle (laurentBound_of_cor2 h) H hne

end Collatz.LaurentCor
