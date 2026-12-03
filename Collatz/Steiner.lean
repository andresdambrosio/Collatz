import Collatz.Forge.Basic

/-!
# Teorema de Steiner (1977): no hay 1-ciclos no triviales

Trabajamos con el mapa acelerado `Collatz.T` (`n/2` si `n` es par, `(3n+1)/2` si es impar),
que es la convención de Steiner y de Lagarias.

Un **1-ciclo** (un "circuito que es ciclo", Davison 1976 / Steiner 1977) es un ciclo formado por
una sola racha de `k ≥ 1` pasos impares seguida de una sola racha de `l ≥ 1` pasos pares. Lo
describimos desde su primer elemento impar `n`: ver `IsOneCycle`.

## La reducción (elemental, probada acá)

* Racha impar: `x` impar ⇒ `T x + 1 = 3(x+1)/2`, así que `2^k (T^k n + 1) = 3^k (n+1)`.
* Racha par: `2^l · T^(k+l) n = T^k n`.
* Juntando y usando que `2^k` y `3^k` son coprimos: `n + 1 = 2^k h` y
  `(2^(k+l) − 3^k) · h = 2^l − 1` (la ecuación de Davison), de donde
  `3^k < 2^(k+l) < 3^k + 2^l` (`diophantine`).
* Por lo tanto `Λ = (k+l) log 2 − k log 3` cumple `0 < Λ < 1/(2^k − 1)`: una aproximación
  exponencialmente buena de `log₂ 3` (`lambda_bounds`).

## La parte profunda (hipótesis explícita)

Una cota inferior efectiva para formas lineales en `log 2`, `log 3` (Baker; en la forma de Rhin)
contradice lo anterior para `k` grande. Esa cota entra como hipótesis `RhinBound H₀`, **no** como
axioma. Con ella `k ≤ 108`, y el caso finito `k ≤ 240` se cierra con `decide +kernel`
(`finite_check`, ~2 s).

Resultado principal: `no_one_cycle`. Ver `Ideas/steiner.md`.
-/

namespace Steiner

open Collatz

/-! ## Definición -/

/-- `n` inicia un **1-ciclo** de `T` con `k` pasos impares y `l` pares: los iterados
`n, T n, …, T^(k-1) n` son impares, `T^k n, …, T^(k+l-1) n` son pares, y `T^(k+l) n = n`. -/
def IsOneCycle (n k l : ℕ) : Prop :=
  0 < n ∧ 1 ≤ k ∧ 1 ≤ l ∧ (∀ i < k, (T^[i] n) % 2 = 1) ∧
    (∀ i < l, (T^[k + i] n) % 2 = 0) ∧ T^[k + l] n = n

/-- El ciclo trivial `1 → 2 → 1` es un 1-ciclo (`k = l = 1`). -/
theorem isOneCycle_one : IsOneCycle 1 1 1 := by
  refine ⟨by norm_num, le_rfl, le_rfl, ?_, ?_, ?_⟩
  · intro i hi; interval_cases i; rfl
  · intro i hi; interval_cases i; rfl
  · rfl

/-! ## Rachas -/

/-- Racha impar: `2^k (T^k n + 1) = 3^k (n + 1)`. -/
theorem odd_run (n : ℕ) : ∀ k, (∀ i < k, (T^[i] n) % 2 = 1) →
    2 ^ k * (T^[k] n + 1) = 3 ^ k * (n + 1)
  | 0, _ => by simp
  | k + 1, h => by
    have ih := odd_run n k (fun i hi => h i (by omega))
    have hk := h k (by omega)
    rw [Function.iterate_succ_apply', T_of_odd hk]
    have e : 2 * ((3 * T^[k] n + 1) / 2 + 1) = 3 * (T^[k] n + 1) := by omega
    calc 2 ^ (k + 1) * ((3 * T^[k] n + 1) / 2 + 1)
        = 2 ^ k * (2 * ((3 * T^[k] n + 1) / 2 + 1)) := by ring
      _ = 3 * (2 ^ k * (T^[k] n + 1)) := by rw [e]; ring
      _ = 3 ^ (k + 1) * (n + 1) := by rw [ih]; ring

/-- Racha par: `2^l · T^l m = m`. -/
theorem even_run (m : ℕ) : ∀ l, (∀ i < l, (T^[i] m) % 2 = 0) → 2 ^ l * T^[l] m = m
  | 0, _ => by simp
  | l + 1, h => by
    have ih := even_run m l (fun i hi => h i (by omega))
    have hl := h l (by omega)
    rw [Function.iterate_succ_apply', T_of_even hl]
    calc 2 ^ (l + 1) * (T^[l] m / 2) = 2 ^ l * (2 * (T^[l] m / 2)) := by ring
      _ = 2 ^ l * T^[l] m := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hl)]
      _ = m := ih

/-! ## La ecuación de Davison y la desigualdad diofántica -/

/-- Ecuación de Davison: un 1-ciclo da `h ≥ 1` con `n + 1 = 2^k h` y
`2^(k+l) h = 3^k h + 2^l − 1`. -/
theorem davison {n k l : ℕ} (H : IsOneCycle n k l) :
    ∃ h, 1 ≤ h ∧ n + 1 = 2 ^ k * h ∧ 2 ^ (k + l) * h + 1 = 3 ^ k * h + 2 ^ l := by
  obtain ⟨-, -, -, hodd, heven, hcyc⟩ := H
  have h1 := odd_run n k hodd
  have h2 : 2 ^ l * T^[l] (T^[k] n) = T^[k] n :=
    even_run _ l (fun i hi => by rw [← Function.iterate_add_apply, Nat.add_comm]; exact heven i hi)
  rw [← Function.iterate_add_apply, Nat.add_comm l k, hcyc] at h2
  -- `2^k ∣ n + 1` por coprimalidad
  have hdvd : 2 ^ k ∣ n + 1 := by
    have : 2 ^ k ∣ 3 ^ k * (n + 1) := ⟨_, h1.symm⟩
    exact (Nat.Coprime.pow k k (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_left this
  obtain ⟨h, hh⟩ := hdvd
  have hpos : 0 < 2 ^ k := by positivity
  have hh1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · simp [h0] at hh
    · exact h0
  refine ⟨h, hh1, hh, ?_⟩
  -- `2^k (2^l n + 1) = 3^k 2^k h`, cancelamos `2^k`
  rw [← h2, hh] at h1
  have h3 : 2 ^ l * n + 1 = 3 ^ k * h := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [h1]; ring
  have : n = 2 ^ k * h - 1 := by omega
  have hk1 : 1 ≤ 2 ^ k * h := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [this] at h3
  rw [pow_add]
  have e : 2 ^ l * (2 ^ k * h - 1) + 2 ^ l = 2 ^ k * 2 ^ l * h := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hk1)]; ring
  omega

/-- Desigualdad diofántica de un 1-ciclo: `3^k < 2^(k+l) < 3^k + 2^l`. -/
theorem diophantine {n k l : ℕ} (H : IsOneCycle n k l) :
    3 ^ k < 2 ^ (k + l) ∧ 2 ^ (k + l) < 3 ^ k + 2 ^ l := by
  have hl : 2 ≤ 2 ^ l := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) H.2.2.1
  obtain ⟨h, hh1, -, e⟩ := davison H
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [Nat.mul_le_mul_right h hc]
  · by_contra hc
    push Not at hc
    nlinarith [Nat.mul_le_mul_right h hc]

/-- Consecuencias: `2^l (2^k − 1) < 3^k` y `l ≤ k`. -/
theorem l_le_k {k l : ℕ} (hk : 1 ≤ k) (h1 : 3 ^ k < 2 ^ (k + l))
    (h2 : 2 ^ (k + l) < 3 ^ k + 2 ^ l) : 2 ^ l * 2 ^ k < 3 ^ k + 2 ^ l ∧ l ≤ k := by
  have a : 2 ^ l * 2 ^ k < 3 ^ k + 2 ^ l := by rw [← pow_add, Nat.add_comm]; exact h2
  refine ⟨a, ?_⟩
  have hk2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have b : 2 ^ l < 3 ^ k := by nlinarith
  have c : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have d : 2 ^ (k + l) < 2 ^ (2 * k + 1) := by
    have : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [pow_succ, ← this]; omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp d
  omega

/-! ## La forma lineal en logaritmos -/

/-- `Λ = (k+l) log 2 − k log 3` cumple `0 < Λ` y `Λ (2^k − 1) < 1`. -/
theorem lambda_bounds {k l : ℕ} (hk : 1 ≤ k) (h1 : 3 ^ k < 2 ^ (k + l))
    (h2 : 2 ^ (k + l) < 3 ^ k + 2 ^ l) :
    0 < ((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ∧
      (((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) * ((2 : ℝ) ^ k - 1) < 1 := by
  obtain ⟨a, -⟩ := l_le_k hk h1 h2
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have h1' : ((3 : ℝ) ^ k) < 2 ^ (k + l) := by exact_mod_cast h1
  have h2' : ((2 : ℝ) ^ (k + l)) < 3 ^ k + 2 ^ l := by exact_mod_cast h2
  have a' : ((2 : ℝ) ^ l) * 2 ^ k < 3 ^ k + 2 ^ l := by exact_mod_cast a
  have hL : ((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
      Real.log ((2 : ℝ) ^ (k + l) / 3 ^ k) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [hL]
  have hx : 1 < (2 : ℝ) ^ (k + l) / 3 ^ k := by rw [one_lt_div h3]; exact h1'
  refine ⟨Real.log_pos hx, ?_⟩
  have hle := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (2 : ℝ) ^ (k + l) / 3 ^ k)
  have hk2 : (1 : ℝ) ≤ 2 ^ k - 1 := by
    have : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  -- `log x · (2^k − 1) ≤ (x − 1)(2^k − 1) < 1`
  have hstep : ((2 : ℝ) ^ (k + l) / 3 ^ k - 1) * (2 ^ k - 1) < 1 := by
    rw [div_sub_one (ne_of_gt h3), div_mul_eq_mul_div, div_lt_one h3]
    nlinarith
  calc Real.log ((2 : ℝ) ^ (k + l) / 3 ^ k) * (2 ^ k - 1)
      ≤ ((2 : ℝ) ^ (k + l) / 3 ^ k - 1) * (2 ^ k - 1) :=
        mul_le_mul_of_nonneg_right hle (by linarith)
    _ < 1 := hstep

/-! ## La hipótesis de Rhin -/

/-- **Cota de Rhin (1987)** para formas lineales en `log 2`, `log 3`, con umbral `H₀`:
para enteros `0 ≤ u₂ ≤ u₁` con `u₁ ≥ H₀`,
`|u₁ log 2 − u₂ log 3| ≥ u₁^(−13.3)`.

Fuente: G. Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, Séminaire de
Théorie des Nombres Paris 1985–86, Progress in Math. 71 (1987), 155–164, Proposición de la p. 160
(`|u₀ + u₁ log 2 + u₂ log 3| ≥ H^(−13.3)`, `H = max(|u₁|, |u₂|)`), tal como la aplican
Simons–de Weger (Acta Arith. 117 (2005), Lema 12, con `u₀ = 0`, `H = u₁ = K + L`, `u₂ = −K`).
No pudimos consultar el original de Rhin: el umbral exacto de `H` que exige no lo verificamos,
por eso queda como parámetro `H₀` (para `H = 1` la desigualdad es falsa: `|log 2 − log 3| < 1`).
`no_one_cycle` funciona con cualquier `H₀ ≤ 241`. Es un resultado de la literatura (método de
Baker / aproximantes de Padé), **no** demostrado aquí. -/
def RhinBound (H₀ : ℕ) : Prop :=
  ∀ u₁ u₂ : ℕ, H₀ ≤ u₁ → u₂ ≤ u₁ →
    (u₁ : ℝ) ^ (-(133 / 10 : ℝ)) ≤ |(u₁ : ℝ) * Real.log 2 - (u₂ : ℝ) * Real.log 3|

/-- `(2k)^14 < 2^k` para `k ≥ 109`. -/
theorem poly_lt_pow : ∀ k, 109 ≤ k → (2 * k) ^ 14 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    -- `(k+1)^14 ≤ 2 k^14` porque `20 (k+1) ≤ 21 k` y `21^14 ≤ 2 · 20^14`
    have a : (20 * (k + 1)) ^ 14 ≤ (21 * k) ^ 14 := Nat.pow_le_pow_left (by omega) 14
    have b : (k + 1) ^ 14 ≤ 2 * k ^ 14 := by
      rw [mul_pow, mul_pow] at a
      have c : (21 : ℕ) ^ 14 ≤ 2 * 20 ^ 14 := by norm_num
      have : 20 ^ 14 * (k + 1) ^ 14 ≤ 20 ^ 14 * (2 * k ^ 14) := by
        calc 20 ^ 14 * (k + 1) ^ 14 ≤ 21 ^ 14 * k ^ 14 := a
          _ ≤ 2 * 20 ^ 14 * k ^ 14 := Nat.mul_le_mul_right _ c
          _ = 20 ^ 14 * (2 * k ^ 14) := by ring
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    calc (2 * (k + 1)) ^ 14 = 2 ^ 14 * (k + 1) ^ 14 := by ring
      _ ≤ 2 ^ 14 * (2 * k ^ 14) := Nat.mul_le_mul_left _ b
      _ = 2 * (2 * k) ^ 14 := by ring
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

/-- Con la cota de Rhin, un 1-ciclo tiene `k ≤ 240` (de hecho `k ≤ 108`). -/
theorem k_le_of_rhin {H₀ n k l : ℕ} (hH : H₀ ≤ 241) (hR : RhinBound H₀) (H : IsOneCycle n k l) :
    k ≤ 240 := by
  by_contra hcon
  push Not at hcon
  have hk : 1 ≤ k := H.2.1
  obtain ⟨d1, d2⟩ := diophantine H
  obtain ⟨-, hlk⟩ := l_le_k hk d1 d2
  obtain ⟨hΛ, hΛ'⟩ := lambda_bounds hk d1 d2
  set Λ := ((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 with hΛdef
  have hr := hR (k + l) k (by omega) (by omega)
  rw [abs_of_pos hΛ] at hr
  set x : ℝ := ((k + l : ℕ) : ℝ) with hxdef
  have hx1 : (1 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast (by omega : 1 ≤ k + l)
  have hx0 : (0 : ℝ) < x := by linarith
  -- `x^(-14) ≤ x^(-13.3) ≤ Λ`
  have h14 : (x ^ 14)⁻¹ ≤ Λ := by
    have : x ^ (-(14 : ℝ)) ≤ x ^ (-(133 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_neg hx0.le, show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at this
    linarith
  have hpos : (0 : ℝ) < x ^ 14 := by positivity
  have hk2 : (0 : ℝ) ≤ 2 ^ k - 1 := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  -- `2^k − 1 < x^14`
  have hlt : (2 : ℝ) ^ k - 1 < x ^ 14 := by
    have : (x ^ 14)⁻¹ * (2 ^ k - 1) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h14 hk2) hΛ'
    rw [inv_mul_lt_iff₀ hpos, mul_one] at this
    exact this
  have hnat : 2 ^ k < (k + l) ^ 14 + 1 := by
    have : ((2 ^ k : ℕ) : ℝ) < (((k + l) ^ 14 + 1 : ℕ) : ℝ) := by
      push_cast; rw [hxdef] at hlt; push_cast at hlt; linarith
    exact_mod_cast this
  have hmono : (k + l) ^ 14 ≤ (2 * k) ^ 14 := Nat.pow_le_pow_left (by omega) 14
  have := poly_lt_pow k (by omega)
  omega

/-! ## El caso finito -/

/-- Chequeo booleano: `(k, l)` no cumple la desigualdad diofántica, salvo `(1, 1)`. -/
def okPair (k l : ℕ) : Bool :=
  !(Nat.blt (3 ^ k) (2 ^ (k + l)) && Nat.blt (2 ^ (k + l)) (3 ^ k + 2 ^ l)) || (k == 1 && l == 1)

/-- Para `k ≤ 240` y `l ≤ k`, la única solución de `3^k < 2^(k+l) < 3^k + 2^l` es `(1, 1)`.
Verificado en el kernel (`decide +kernel`, ~2 s, aritmética GMP). -/
theorem finite_check :
    (List.range 241).all (fun k => (List.range (k + 1)).all (fun l => okPair k l)) = true := by
  decide +kernel

theorem small_case {k l : ℕ} (hk : k ≤ 240) (hl : l ≤ k) (h1 : 3 ^ k < 2 ^ (k + l))
    (h2 : 2 ^ (k + l) < 3 ^ k + 2 ^ l) : k = 1 ∧ l = 1 := by
  have := List.all_eq_true.mp finite_check k (List.mem_range.mpr (by omega))
  have := List.all_eq_true.mp this l (List.mem_range.mpr (by omega))
  have e1 : Nat.blt (3 ^ k) (2 ^ (k + l)) = true := Nat.blt_eq.mpr h1
  have e2 : Nat.blt (2 ^ (k + l)) (3 ^ k + 2 ^ l) = true := Nat.blt_eq.mpr h2
  simpa [okPair, e1, e2] using this

/-! ## Teorema de Steiner -/

/-- **Teorema de Steiner (1977)**, condicional a la cota de Rhin: el único 1-ciclo de `T`
sobre los positivos es el trivial `1 → 2 → 1`. -/
theorem no_one_cycle {H₀ : ℕ} (hH : H₀ ≤ 241) (hR : RhinBound H₀) {n k l : ℕ}
    (H : IsOneCycle n k l) : n = 1 ∧ k = 1 ∧ l = 1 := by
  have hk240 := k_le_of_rhin hH hR H
  obtain ⟨d1, d2⟩ := diophantine H
  obtain ⟨-, hlk⟩ := l_le_k H.2.1 d1 d2
  obtain ⟨rfl, rfl⟩ := small_case hk240 hlk d1 d2
  obtain ⟨h, -, hn, e⟩ := davison H
  norm_num at e hn
  omega

/-- Sin hipótesis: la reducción de Steiner a la desigualdad diofántica, y su cierre para
`k ≤ 240`. Lo único que falta para el teorema completo es descartar `k > 240`. -/
theorem no_one_cycle_of_small {n k l : ℕ} (H : IsOneCycle n k l) (hk : k ≤ 240) :
    n = 1 ∧ k = 1 ∧ l = 1 := by
  obtain ⟨d1, d2⟩ := diophantine H
  obtain ⟨-, hlk⟩ := l_le_k H.2.1 d1 d2
  obtain ⟨rfl, rfl⟩ := small_case hk hlk d1 d2
  obtain ⟨h, -, hn, e⟩ := davison H
  norm_num at e hn
  omega

end Steiner
