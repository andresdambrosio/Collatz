import Collatz.TwoCycle
import Collatz.CycleBound34

/-!
# Sin 1-ciclos ni 2-ciclos, con una cota publicada sin umbral (Laurent 2008)

`Collatz/Steiner.lean` y `Collatz/TwoCycle.lean` usan como hipótesis la cota de Rhin (1987), con un umbral `H₀` que
no pudimos verificar en la fuente. Acá cambiamos de hipótesis: una cota de **Laurent (2008)** para formas lineales en
dos logaritmos, que vale para todo `H`, mucho más débil que la de Rhin (decae como `exp(−c (log H)²)` y no como una
potencia de `H`). Alcanza porque los ciclos ya son largos: `K ≥ 190 537` pasos impares
(`Collatz.syracuse_cycle_length_ge_190537`, descenso hasta `2^34` con `native_decide`).

## La hipótesis
M. Laurent, *Linear forms in two logarithms and interpolation determinants II*, Acta Arith. 133 (2008), 325–348.
Para `α₁, α₂` algebraicos multiplicativamente independientes y `Λ = b₂ log α₂ − b₁ log α₁` (`b₁, b₂ ≥ 1`):
`log |Λ| ≥ −25,2 D⁴ (max{log b' + c, m/D, …})² log A₁ log A₂`, con `b' = b₁/(D log A₂) + b₂/(D log A₁)` y
`log Aᵢ ≥ max{h(αᵢ), |log αᵢ|/D, 1/D}`. **Verificado en la fuente** (2026-12-11, PDF de Acta Arith., §1, p. 328, Tabla 1):
Corolario 1 (`α₁, α₂` multiplicativamente independientes): `−C₁(m) D⁴ (max{log b' + 0,21, m/D, 1})² log A₁ log A₂`;
Corolario 2 (además `α₁, α₂, log α₁, log α₂` reales positivos): `−C₂(m) D⁴ (max{log b' + 0,38, m/D, 1})² log A₁ log A₂`,
para cada par de la Tabla 1 (`m = 10, 12, …, 30`; `C₁(20) = 25,2`, `C₂(10) = 25,2`, `C₂(12) = 23,4`). Las dos citas de
segunda mano que usábamos (arXiv:2002.11366, Prop. 2.1: Cor. 2 con `m = 10`; arXiv:2408.04982, Lema 3.1: Cor. 1 con
`m = 20`) son lecturas correctas de esa tabla. `D = [ℚ(α₁,α₂):ℚ]/[ℝ(α₁,α₂):ℝ] = 1`, `|αᵢ| ≥ 1`, `b₁, b₂ ≥ 1`.
Con `α₂ = 2`, `α₁ = 3`, `D = 1`, `log A₂ = 1`, `log A₁ = log 3`, `b₂ = u₁`, `b₁ = u₂ ≤ u₁`: `b' = u₂ + u₁/log 3 ≤ 2u₁`
y `25,2 log 3 < 28`. Las dos versiones implican entonces `LaurentBound`, que toma lo peor de cada una
(`c = 0,38`, que vale para `b' ≤ 2u₁` porque `log` es creciente, y el piso `20`).

Es un resultado de la literatura (método de Baker), **no** demostrado aquí.
-/

namespace Collatz.Laurent

open Collatz.TwoCycle TerrasDensity

/-- `max (log (2u) + 0,38) 20`. -/
noncomputable def lmax (u : ℕ) : ℝ := max (Real.log (2 * u) + 0.38) 20

/-- **Cota de Laurent (2008)** para `|u₁ log 2 − u₂ log 3|`, en la forma más débil de las dos citadas (ver arriba). -/
def LaurentBound : Prop :=
  ∀ u₁ u₂ : ℕ, 1 ≤ u₂ → u₂ ≤ u₁ →
    Real.exp (-(28 * lmax u₁ ^ 2)) ≤ |(u₁ : ℝ) * Real.log 2 - (u₂ : ℝ) * Real.log 3|

/-! ## La cuenta real -/

theorem key_real {K u : ℕ} (hK : 190537 ≤ K) (hu : 1 ≤ u) (hu2 : u ≤ 2 * K) :
    56 * lmax u ^ 2 + 2 < (K : ℝ) / 4 := by
  have hK' : (190537 : ℝ) ≤ K := by exact_mod_cast hK
  set s : ℝ := Real.sqrt K with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = K := Real.sq_sqrt (by linarith)
  have hs436 : 436 ≤ s := by nlinarith
  -- log (2u) ≤ log (4K) = 2 log (2s) ≤ s/64 − 2 + 16 log 2
  have hlog2 : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
  have h2u : Real.log (2 * u) ≤ Real.log (4 * K) := by
    apply Real.log_le_log (by have : (1 : ℝ) ≤ u := by exact_mod_cast hu
                              linarith)
    have : (u : ℝ) ≤ 2 * K := by exact_mod_cast hu2
    linarith
  have h4K : Real.log (4 * K) = 2 * Real.log (2 * s) := by
    rw [← Real.log_rpow (by positivity)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast; rw [mul_pow, hss]; norm_num
  have h2s : Real.log (2 * s) ≤ 2 * s / 256 - 1 + 8 * Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * s / 256 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
    linarith
  have ha : Real.log (2 * u) + 0.38 ≤ s / 64 + 9.48 := by nlinarith
  have hm : lmax u ^ 2 ≤ (s / 64 + 9.48) ^ 2 + 400 := by
    unfold lmax
    rcases le_total (Real.log (2 * u) + 0.38) 20 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  rw [← hss]
  nlinarith

/-- De `key_real`: `exp(28 M²) + 1 ≤ 2^k` y `3^K (exp(28 M²) + 1)² < 4^K`. -/
theorem exp_bounds {K u : ℕ} (hK : 190537 ≤ K) (hu : 1 ≤ u) (hu2 : u ≤ 2 * K) :
    Real.exp (28 * lmax u ^ 2) + 1 ≤ 2 ^ K ∧
      (3 : ℝ) ^ K * (Real.exp (28 * lmax u ^ 2) + 1) ^ 2 < 4 ^ K := by
  have hk := key_real hK hu hu2
  set B := Real.exp (28 * lmax u ^ 2)
  have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
  have hB2 : B + 1 ≤ Real.exp (28 * lmax u ^ 2 + Real.log 2) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]; linarith
  have hlog2 : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog43 : 1 / 4 ≤ Real.log (4 / 3) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at this ⊢; linarith
  have hK' : (190537 : ℝ) ≤ K := by exact_mod_cast hK
  have hm0 : 0 ≤ lmax u ^ 2 := sq_nonneg _
  constructor
  · calc B + 1 ≤ Real.exp (28 * lmax u ^ 2 + Real.log 2) := hB2
      _ ≤ Real.exp (K * Real.log 2) := Real.exp_le_exp.2 (by nlinarith)
      _ = 2 ^ K := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  · have hsq : (B + 1) ^ 2 ≤ Real.exp (2 * (28 * lmax u ^ 2 + Real.log 2)) := by
      rw [show 2 * (28 * lmax u ^ 2 + Real.log 2) = (28 * lmax u ^ 2 + Real.log 2) +
        (28 * lmax u ^ 2 + Real.log 2) by ring, Real.exp_add]
      nlinarith [Real.exp_pos (28 * lmax u ^ 2 + Real.log 2)]
    have hlt : Real.exp (2 * (28 * lmax u ^ 2 + Real.log 2)) < (4 / 3 : ℝ) ^ K := by
      rw [← Real.exp_log (show (0 : ℝ) < (4 / 3) ^ K by positivity), Real.log_pow]
      have hKl : (K : ℝ) / 4 ≤ K * Real.log (4 / 3) := by
        have := mul_le_mul_of_nonneg_left hlog43 (show (0 : ℝ) ≤ K by positivity); linarith
      have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      exact Real.exp_lt_exp.2 (by linarith)
    have h43 : (3 : ℝ) ^ K * (4 / 3) ^ K = 4 ^ K := by
      rw [← mul_pow]; norm_num
    calc (3 : ℝ) ^ K * (B + 1) ^ 2 < 3 ^ K * (4 / 3) ^ K :=
          mul_lt_mul_of_pos_left (hsq.trans_lt hlt) (by positivity)
      _ = 4 ^ K := h43

/-! ## 2-ciclos -/

/-- Las cotas de `core` sin la hipótesis de Rhin: `0 ≤ Λ ≤ 3^{k₁}/(2^K − 3^{k₁})`, `2^K > 3^{k₁}` y `L ≤ K`. -/
theorem core_bounds {x y k₁ l₁ k₂ l₂ : ℕ} (hx : 1 ≤ x)
    (hk : k₁ ≤ k₂) (hK : 1000 ≤ k₁ + k₂) (hl₁ : 1 ≤ l₁)
    (e1 : 2 ^ k₁ * (2 ^ l₁ * y + 1) = 3 ^ k₁ * (x + 1))
    (e2 : 2 ^ k₂ * (2 ^ l₂ * x + 1) = 3 ^ k₂ * (y + 1)) :
    0 ≤ ((k₁ + k₂ + (l₁ + l₂) : ℕ) : ℝ) * Real.log 2 - ((k₁ + k₂ : ℕ) : ℝ) * Real.log 3 ∧
    ((k₁ + k₂ + (l₁ + l₂) : ℕ) : ℝ) * Real.log 2 - ((k₁ + k₂ : ℕ) : ℝ) * Real.log 3 ≤
      (3 : ℝ) ^ k₁ / (2 ^ (k₁ + k₂) - 3 ^ k₁) ∧
    (0 : ℝ) < 2 ^ (k₁ + k₂) - 3 ^ k₁ ∧ l₁ + l₂ ≤ k₁ + k₂ := by
  set K := k₁ + k₂ with hKdef
  set L := l₁ + l₂ with hLdef
  have hk₂ : 2 ≤ k₂ := by omega
  have hkey := key_ineq hx hk₂ hl₁ e1 e2
  -- en ℕ-forma real: D (2^K − 3^{k₁}) ≤ 3^{2k₁+k₂}
  have hPQ : (2 : ℝ) ^ k₁ * 2 ^ k₂ = 2 ^ K := by rw [← pow_add]
  have hRS : (3 : ℝ) ^ k₁ * 3 ^ k₂ = 3 ^ K := by rw [← pow_add]
  have hPQUV : (2 : ℝ) ^ k₁ * 2 ^ k₂ * 2 ^ l₁ * 2 ^ l₂ = 2 ^ (K + L) := by
    rw [hPQ, mul_assoc, ← pow_add, ← pow_add]
  rw [hPQUV, hRS, hPQ] at hkey
  -- 2·3^{k₁} ≤ 2^K (porque 2k₁ ≤ K y K ≥ 4)
  have h2R : (2 : ℝ) * 3 ^ k₁ ≤ 2 ^ K := by
    have hn : 2 * 3 ^ k₁ ≤ 2 ^ K := by
      have a : (2 * 3 ^ k₁) ^ 2 ≤ (2 ^ K) ^ 2 := by
        calc (2 * 3 ^ k₁) ^ 2 = 4 * 9 ^ k₁ := by rw [mul_pow, ← pow_mul, mul_comm k₁ 2, pow_mul]; norm_num
          _ ≤ 4 * 3 ^ K := by
              apply Nat.mul_le_mul_left
              rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
              exact Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ 4 ^ K := by
              have hlt := three_pow_mul_poly_lt K hK
              have hA : 4 ≤ ((2 * K) ^ 14 + 1) ^ 2 := by
                have : 2 ≤ (2 * K) ^ 14 + 1 := by have := Nat.one_le_pow 14 (2 * K) (by omega); omega
                calc 4 = 2 ^ 2 := by norm_num
                  _ ≤ ((2 * K) ^ 14 + 1) ^ 2 := Nat.pow_le_pow_left this 2
              exact ((Nat.mul_le_mul_right (3 ^ K) hA).trans (le_of_eq (mul_comm _ _))).trans hlt.le
          _ = (2 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp a
    exact_mod_cast hn
  have hR0 : (0 : ℝ) < 3 ^ k₁ := by positivity
  have hden : (0 : ℝ) < 2 ^ K - 3 ^ k₁ := by linarith
  set D : ℝ := 2 ^ (K + L) - 3 ^ K with hD
  -- D > 0 (de `x D ≥ RS` en `key_ineq`; acá lo rederivamos de la desigualdad: D ≥ 0 basta con Rhin)
  -- Λ = log (2^{K+L}/3^K) ≤ D / 3^K ≤ 3^{k₁}/(2^K − 3^{k₁})
  have h3K : (0 : ℝ) < 3 ^ K := by positivity
  have hDle : D / 3 ^ K ≤ 3 ^ k₁ / (2 ^ K - 3 ^ k₁) := by
    rw [div_le_div_iff₀ h3K hden]
    calc D * (2 ^ K - 3 ^ k₁) ≤ 3 ^ k₁ * 3 ^ k₁ * 3 ^ k₂ := hkey
      _ = 3 ^ k₁ * 3 ^ K := by rw [← hRS]; ring
  set Λ : ℝ := ((K + L : ℕ) : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 with hΛ
  have hΛeq : Λ = Real.log (2 ^ (K + L) / 3 ^ K) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hΛle : Λ ≤ D / 3 ^ K := by
    rw [hΛeq]
    have hpos : (0 : ℝ) < 2 ^ (K + L) / 3 ^ K := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    calc Real.log (2 ^ (K + L) / 3 ^ K) ≤ 2 ^ (K + L) / 3 ^ K - 1 := this
      _ = D / 3 ^ K := by rw [hD]; field_simp
  -- K + L ≤ 2K: de D ≤ 3^K (pues D·3^{k₁} ≤ D(2^K − 3^{k₁}) ≤ 3^{k₁} 3^K)
  have hL : L ≤ K := by
    by_contra hcon; push Not at hcon
    have hbig : (2 : ℝ) ^ (K + L) ≥ 2 ^ (2 * K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (2 * K + 1) = 2 * 4 ^ K := by rw [pow_succ, pow_mul]; norm_num; ring
    have h34 : (3 : ℝ) ^ K ≤ 4 ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    -- D ≥ 4^K, pero D · 3^{k₁} ≤ 3^{k₁} 3^K
    have hDge : D ≥ 4 ^ K := by rw [hD]; linarith
    have : D * (2 ^ K - 3 ^ k₁) ≤ 3 ^ k₁ * 3 ^ K := by
      calc D * (2 ^ K - 3 ^ k₁) ≤ 3 ^ k₁ * 3 ^ k₁ * 3 ^ k₂ := hkey
        _ = 3 ^ k₁ * 3 ^ K := by rw [← hRS]; ring
    have h1 : (3 : ℝ) ^ k₁ ≤ 2 ^ K - 3 ^ k₁ := by linarith
    have : D * 3 ^ k₁ ≤ 3 ^ k₁ * 3 ^ K := le_trans (mul_le_mul_of_nonneg_left h1 (by linarith)) this
    have : D ≤ 3 ^ K := by nlinarith
    have h3lt : (3 : ℝ) ^ K < 4 ^ K := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hΛpos : 0 ≤ Λ := by
    -- 2^{K+L} > 3^K: si no, D ≤ 0 y entonces x D ≥ RS > 0 sería falso; lo obtenemos de e1, e2 vía key_ineq no; usamos
    -- directamente: 3^K < 2^{K+L} por el sándwich exacto (`x D = RS + P X`, X ≥ 0).
    rw [hΛeq]
    apply Real.log_nonneg
    rw [le_div_iff₀ h3K, one_mul]
    -- de las ecuaciones: (x+1)(y+1) 3^K = 2^{K} (2^{l₁} y + 1)(2^{l₂} x + 1) ≤ ...; usamos D ≥ 0 de la forma
    have E1 : (2 : ℝ) ^ k₁ * (2 ^ l₁ * y + 1) = 3 ^ k₁ * (x + 1) := by exact_mod_cast e1
    have E2 : (2 : ℝ) ^ k₂ * (2 ^ l₂ * x + 1) = 3 ^ k₂ * (y + 1) := by exact_mod_cast e2
    have hxr' : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    -- 3^K (x+1)(y+1) = 2^K (2^{l₁} y + 1)(2^{l₂} x + 1) ≤ 2^{K+L} (x+1)(y+1)
    have hprod : (3 : ℝ) ^ K * ((x + 1) * (y + 1)) = 2 ^ K * ((2 ^ l₁ * y + 1) * (2 ^ l₂ * x + 1)) := by
      rw [← hRS, ← hPQ]; linear_combination (-((2 : ℝ) ^ k₂ * (2 ^ l₂ * x + 1))) * E1 + (-((3 : ℝ) ^ k₁ * (x + 1))) * E2
    have hU : (1 : ℝ) ≤ 2 ^ l₁ := one_le_pow₀ (by norm_num)
    have hV : (1 : ℝ) ≤ 2 ^ l₂ := one_le_pow₀ (by norm_num)
    have hb1 : (2 : ℝ) ^ l₁ * y + 1 ≤ 2 ^ l₁ * (y + 1) := by nlinarith
    have hb2 : (2 : ℝ) ^ l₂ * x + 1 ≤ 2 ^ l₂ * (x + 1) := by nlinarith
    have hmul : ((2 : ℝ) ^ l₁ * y + 1) * ((2 : ℝ) ^ l₂ * x + 1) ≤ (2 : ℝ) ^ L * ((x + 1) * (y + 1)) := by
      rw [hLdef, pow_add]
      calc ((2 : ℝ) ^ l₁ * y + 1) * ((2 : ℝ) ^ l₂ * x + 1) ≤ ((2 : ℝ) ^ l₁ * (y + 1)) * ((2 : ℝ) ^ l₂ * (x + 1)) :=
            mul_le_mul hb1 hb2 (by positivity) (by positivity)
        _ = _ := by ring
    have : (3 : ℝ) ^ K * ((x + 1) * (y + 1)) ≤ 2 ^ (K + L) * ((x + 1) * (y + 1)) := by
      rw [hprod]
      calc (2 : ℝ) ^ K * (((2 : ℝ) ^ l₁ * y + 1) * ((2 : ℝ) ^ l₂ * x + 1))
          ≤ (2 : ℝ) ^ K * ((2 : ℝ) ^ L * ((x + 1) * (y + 1))) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (2 : ℝ) ^ (K + L) * ((x + 1) * (y + 1)) := by rw [pow_add]; ring
    exact le_of_mul_le_mul_right this (by positivity)
  exact ⟨hΛpos, hΛle.trans hDle, hden, hL⟩

theorem K_ge_190537 {n k₁ l₁ k₂ l₂ : ℕ} (H : IsTwoCycle n k₁ l₁ k₂ l₂) (hne : n ≠ 1) :
    190537 ≤ k₁ + k₂ := by
  obtain ⟨hk1, -, -, -, h1, h2, h3, h4, hc⟩ := H
  have hn : n % 2 = 1 := h1 0 hk1
  have hoc : oc n (k₁ + l₁ + k₂ + l₂) = k₁ + k₂ := by
    rw [oc_add, oc_add, oc_add, oc_odd_run n k₁ h1,
      oc_even_run _ l₁ (fun i hi => by rw [iter_comm]; exact h2 i hi),
      oc_odd_run _ k₂ (fun i hi => by rw [iter_comm]; exact h3 i hi),
      oc_even_run _ l₂ (fun i hi => by
        rw [iter_comm]; exact h4 i hi)]
    ring
  have hs := syracuse_oc hn (k₁ + l₁ + k₂ + l₂)
  rw [hoc, hc, oddPart_of_odd (Nat.odd_iff.mpr hn)] at hs
  exact syracuse_cycle_length_ge_190537 hn (by omega) hs hne

theorem core_laurent {x y k₁ l₁ k₂ l₂ : ℕ} (hL : LaurentBound) (hx : 1 ≤ x)
    (hk : k₁ ≤ k₂) (hK : 190537 ≤ k₁ + k₂) (hl₁ : 1 ≤ l₁)
    (e1 : 2 ^ k₁ * (2 ^ l₁ * y + 1) = 3 ^ k₁ * (x + 1))
    (e2 : 2 ^ k₂ * (2 ^ l₂ * x + 1) = 3 ^ k₂ * (y + 1)) : False := by
  obtain ⟨hΛ0, hΛle, hden, hLK⟩ := core_bounds hx hk (by omega) hl₁ e1 e2
  set K := k₁ + k₂ with hKdef
  set u := K + (l₁ + l₂) with hu
  have hb := hL u K (by omega) (by omega)
  rw [abs_of_nonneg hΛ0] at hb
  obtain ⟨-, h4⟩ := exp_bounds (u := u) hK (by omega) (by omega)
  set B := Real.exp (28 * lmax u ^ 2)
  have hBpos : 0 < B := Real.exp_pos _
  have hinv : B⁻¹ = Real.exp (-(28 * lmax u ^ 2)) := (Real.exp_neg _).symm
  -- 1/B ≤ 3^{k₁}/(2^K − 3^{k₁})  ⇒  2^K ≤ 3^{k₁} (B + 1)
  have h1 : B⁻¹ ≤ (3 : ℝ) ^ k₁ / (2 ^ K - 3 ^ k₁) := by rw [hinv]; exact hb.trans hΛle
  rw [inv_le_iff_one_le_mul₀ hBpos, div_mul_eq_mul_div, le_div_iff₀ hden, one_mul] at h1
  have h2 : (2 : ℝ) ^ K ≤ 3 ^ k₁ * (B + 1) := by nlinarith
  have h9 : ((3 : ℝ) ^ k₁) ^ 2 ≤ 3 ^ K := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : (4 : ℝ) ^ K ≤ 3 ^ K * (B + 1) ^ 2 := by
    have h22 : ((2 : ℝ) ^ K) ^ 2 ≤ (3 ^ k₁ * (B + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have e : ((2 : ℝ) ^ K) ^ 2 = 4 ^ K := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e, mul_pow] at h22
    exact h22.trans (mul_le_mul_of_nonneg_right h9 (by positivity))
  linarith

/-- **No hay 2-ciclos**, condicional sólo a la cota de Laurent (2008), sin umbral. Usa `native_decide`
(cota de ciclos `K ≥ 190 537`). -/
theorem no_two_cycle (hL : LaurentBound) {n k₁ l₁ k₂ l₂ : ℕ}
    (H : IsTwoCycle n k₁ l₁ k₂ l₂) (hne : n ≠ 1) : False := by
  have hK := K_ge_190537 H hne
  obtain ⟨e1, e2⟩ := equations H
  obtain ⟨hk1, hl1, hk2, hl2, h1, -, -, -, -⟩ := H
  have hn : 1 ≤ n := by have := h1 0 hk1; simp only [Function.iterate_zero, id] at this; omega
  have hy : 1 ≤ T^[k₁ + l₁] n := by
    have : 0 < T^[k₁ + l₁] n := by
      clear e1 e2
      induction (k₁ + l₁) with
      | zero => simp only [Function.iterate_zero, id]; omega
      | succ s ih => rw [Function.iterate_succ_apply']; exact T_pos ih
    omega
  rcases le_total k₁ k₂ with hk | hk
  · exact core_laurent hL hn hk (by omega) hl1 e1 e2
  · exact core_laurent hL hy hk (by omega) hl2 e2 e1

/-! ## 1-ciclos -/

theorem k_ge_190537 {n k l : ℕ} (H : Steiner.IsOneCycle n k l) (hne : n ≠ 1) : 190537 ≤ k := by
  obtain ⟨-, hk1, -, h1, h2, hc⟩ := H
  have hn : n % 2 = 1 := h1 0 hk1
  have hoc : oc n (k + l) = k := by
    rw [oc_add, oc_odd_run n k h1, oc_even_run _ l (fun i hi => by rw [iter_comm]; exact h2 i hi)]
    ring
  have hs := syracuse_oc hn (k + l)
  rw [hoc, hc, oddPart_of_odd (Nat.odd_iff.mpr hn)] at hs
  exact syracuse_cycle_length_ge_190537 hn (by omega) hs hne

/-- **Steiner (1977), condicional sólo a Laurent (2008):** el único 1-ciclo es `1 → 2 → 1`. -/
theorem no_one_cycle (hL : LaurentBound) {n k l : ℕ} (H : Steiner.IsOneCycle n k l) :
    n = 1 ∧ k = 1 ∧ l = 1 := by
  by_cases hne : n = 1
  · subst hne
    obtain ⟨d1, d2⟩ := Steiner.diophantine H
    obtain ⟨-, hlk⟩ := Steiner.l_le_k H.2.1 d1 d2
    by_cases hk : k ≤ 240
    · exact Steiner.no_one_cycle_of_small H hk
    · exfalso
      -- n = 1 con k ≥ 2 pasos impares es imposible: T 1 = 2 es par
      have h1 := H.2.2.2.1 1 (by omega)
      simp [Collatz.T] at h1
  have hk := k_ge_190537 H hne
  obtain ⟨d1, d2⟩ := Steiner.diophantine H
  obtain ⟨-, hlk⟩ := Steiner.l_le_k H.2.1 d1 d2
  obtain ⟨hΛ, hΛ'⟩ := Steiner.lambda_bounds H.2.1 d1 d2
  have hb := hL (k + l) k (by omega) (by omega)
  rw [abs_of_pos hΛ] at hb
  obtain ⟨h2k, -⟩ := exp_bounds (u := k + l) hk (by omega) (by omega)
  set B := Real.exp (28 * lmax (k + l) ^ 2)
  have hBpos : 0 < B := Real.exp_pos _
  have hinv : B⁻¹ = Real.exp (-(28 * lmax (k + l) ^ 2)) := (Real.exp_neg _).symm
  have hk2 : (0 : ℝ) ≤ 2 ^ k - 1 := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  have : B⁻¹ * (2 ^ k - 1) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hinv ▸ hb) hk2) hΛ'
  rw [inv_mul_lt_iff₀ hBpos, mul_one] at this
  linarith

end Collatz.Laurent
