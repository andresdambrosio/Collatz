import Collatz.CycleBound

/-!
# Eliahou paramétrico: cota de ciclos por vecinos de Farey

Un ciclo no trivial de Syracuse con `k` pasos impares y `A = sExpSum n k`, todos sus elementos `≥ M`,
cumple `3^k < 2^A` y `A·log 2 ≤ k·log(3 + 1/M)`: o sea `A/k ∈ (log₂ 3, log₂(3 + 1/M)]`. Si `p/q < log₂ 3` y
`log₂(3 + 1/M) < P/Q` son vecinos de Farey (`q·P = p·Q + 1`), toda fracción estrictamente entre ellos tiene
denominador `≥ q + Q` (lema de la mediante), así que `k ≥ q + Q`.

Esto reemplaza la tabla de 15 600 filas de `CycleBound/Table.lean` por un certificado de cuatro números, y
sirve para cualquier `M`. Los certificados salen de `scripts/eliahou_cert.py` (Stern–Brocot). Las cotas de
`log 2` y `log 3` se certifican con la serie de `log(1 - x)` en `x = 1/4` y `x = 1/9` (error `< 10⁻²⁶`).

Es el argumento clásico de Eliahou (1993) en la forma de la "barrera de Dirichlet": ninguna cota sobre el
tamaño de `2^A − 3^k` excluye ciclos de todo largo (ver `docs/prior_art_global.md`).
-/

namespace Collatz

/-- **Lema de la mediante.** Si `q·P = p·Q + 1` y `p/q < A/k < P/Q`, entonces `k ≥ q + Q`. -/
theorem farey_mediant {p q P Q A k : ℕ} (hdet : q * P = p * Q + 1) (h1 : k * p < A * q)
    (h2 : A * Q < k * P) : q + Q ≤ k := by
  -- k = q·(kP − AQ) + Q·(Aq − kp), con los dos paréntesis ≥ 1
  have e : k = q * (k * P - A * Q) + Q * (A * q - k * p) := by
    zify [h1.le, h2.le]
    have : (q : ℤ) * P = p * Q + 1 := by exact_mod_cast hdet
    linear_combination (-(k : ℤ)) * this
  have ha : 1 ≤ k * P - A * Q := by omega
  have hb : 1 ≤ A * q - k * p := by omega
  calc q + Q = q * 1 + Q * 1 := by ring
    _ ≤ q * (k * P - A * Q) + Q * (A * q - k * p) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb)
    _ = k := e.symm

/-! ## Cotas certificadas de `log 2` y `log 3` -/

/-- `Σ_{i<44} (1/4)^{i+1}/(i+1)`. -/
def su : ℚ := 104832114371841793391308718259346203472980737 / 364402666729999145218562902554822952825651200
/-- `Σ_{i<28} (1/9)^{i+1}/(i+1)`. -/
def sv : ℚ := 550070924203794722662701403578762383 / 4670205018391226030868163519918210800

theorem su_sum : ∑ i ∈ Finset.range 44, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) = (su : ℝ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, su]; push_cast; norm_num

theorem sv_sum : ∑ i ∈ Finset.range 28, (1 / 9 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) = (sv : ℝ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sv]; push_cast; norm_num

theorem log_three_quarters : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

theorem log_eight_ninths : Real.log (8 / 9) = 3 * Real.log 2 - 2 * Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
  push_cast; ring

/-- `|su − (2 log 2 − log 3)| ≤ 1/(3·4^44)`. -/
theorem su_err : |(su : ℝ) - (2 * Real.log 2 - Real.log 3)| ≤ 1 / (3 * 4 ^ 44) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 4 : ℝ)) (by norm_num) 44
  rw [su_sum, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, log_three_quarters] at h
  have e : (su : ℝ) - (2 * Real.log 2 - Real.log 3) = (su : ℝ) + (Real.log 3 - 2 * Real.log 2) := by ring
  rw [e]; refine h.trans (le_of_eq ?_); norm_num

/-- `|sv − (2 log 3 − 3 log 2)| ≤ 1/(8·9^28)`. -/
theorem sv_err : |(sv : ℝ) - (2 * Real.log 3 - 3 * Real.log 2)| ≤ 1 / (8 * 9 ^ 28) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 9 : ℝ)) (by norm_num) 28
  rw [sv_sum, show (1 : ℝ) - 1 / 9 = 8 / 9 by norm_num, log_eight_ninths] at h
  have e : (sv : ℝ) - (2 * Real.log 3 - 3 * Real.log 2) = (sv : ℝ) + (3 * Real.log 2 - 2 * Real.log 3) := by ring
  rw [e]; refine h.trans (le_of_eq ?_); norm_num

/-- Error total para `log 2` y `log 3` (`log 2 = sv + 2 su`, `log 3 = 2 sv + 3 su` salvo el error). -/
def eps : ℚ := 3 * (1 / (3 * 4 ^ 44)) + 2 * (1 / (8 * 9 ^ 28))

theorem log2_bounds : ((sv + 2 * su - eps : ℚ) : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ((sv + 2 * su + eps : ℚ) : ℝ) := by
  have hu := abs_le.mp su_err; have hv := abs_le.mp sv_err
  simp only [eps]; push_cast
  constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]

theorem log3_bounds : ((2 * sv + 3 * su - eps : ℚ) : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ ((2 * sv + 3 * su + eps : ℚ) : ℝ) := by
  have hu := abs_le.mp su_err; have hv := abs_le.mp sv_err
  simp only [eps]; push_cast
  constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]

/-! ## La cota de ciclos -/

/-- **Eliahou paramétrico.** Si todo impar `1 < n < M` desciende y `p/q`, `P/Q` son vecinos de Farey con
`p/q < log₂ 3` y `log₂(3 + 1/M) < P/Q` (las dos desigualdades como desigualdades racionales chequeables, usando
las cotas certificadas de `log 2` y `log 3`), todo ciclo no trivial de Syracuse tiene al menos `q + Q` pasos. -/
theorem syracuse_cycle_ge_of_farey {M p q P Q : ℕ} (hM : 0 < M) (hD : DescendsBelow M)
    (hdet : q * P = p * Q + 1)
    (h1 : (p : ℚ) * (sv + 2 * su + eps) < q * (2 * sv + 3 * su - eps))
    (h2 : (Q : ℚ) * (2 * sv + 3 * su + eps + 1 / (3 * M)) < P * (sv + 2 * su - eps))
    {n k : ℕ} (hn : n % 2 = 1) (hk : 0 < k) (h : syracuse^[k] n = n) (hne : n ≠ 1) :
    q + Q ≤ k := by
  set A := sExpSum n k
  have hn0 : 0 < n := by omega
  -- todos los elementos del ciclo son ≥ M
  have hge : ∀ i < k, M ≤ syracuse^[i] n := fun i _ =>
    syracuse_cycle_ge_of_descends hD (iterate_syracuse_odd hn i) hk (iterate_syracuse_periodic h i)
      (fun h1' => hne (eq_one_of_iterate_syracuse_eq_one h (by omega) h1'))
  have hup : n ≤ syracuse^[k] n := h.ge
  have hlog := ascent_bound_log k hM hn0 hge hup
  have h3 : 3 ^ k < 2 ^ A := (cycle_sandwich hk hn0 hge h).1
  obtain ⟨l2lo, l2hi⟩ := log2_bounds
  obtain ⟨l3lo, l3hi⟩ := log3_bounds
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  -- k log 3 < A log 2
  have hA : (k : ℝ) * Real.log 3 < A * Real.log 2 := by
    have : ((3 : ℝ) ^ k) < 2 ^ A := by exact_mod_cast h3
    have := Real.log_lt_log (by positivity) this
    rwa [Real.log_pow, Real.log_pow] at this
  -- log(3 + 1/M) ≤ log 3 + 1/(3M)
  have hl3M : Real.log (3 + 1 / M) ≤ Real.log 3 + 1 / (3 * M) := by
    have e : (3 : ℝ) + 1 / M = 3 * (1 + 1 / (3 * M)) := by field_simp
    rw [e, Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * M) by positivity)
    linarith
  have hB : (A : ℝ) * Real.log 2 ≤ k * (Real.log 3 + 1 / (3 * M)) :=
    hlog.trans (mul_le_mul_of_nonneg_left hl3M hkr.le)
  -- las desigualdades racionales, pasadas a ℝ
  have h1r : (p : ℝ) * ((sv + 2 * su + eps : ℚ) : ℝ) < q * ((2 * sv + 3 * su - eps : ℚ) : ℝ) := by
    exact_mod_cast h1
  have h2r : (Q : ℝ) * (((2 * sv + 3 * su + eps : ℚ) : ℝ) + 1 / (3 * M)) < P * ((sv + 2 * su - eps : ℚ) : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr h2
    push_cast at this ⊢; linarith
  -- p log 2 < q log 3  y  Q (log 3 + 1/(3M)) < P log 2
  have hp : (p : ℝ) * Real.log 2 < q * Real.log 3 := by
    have hp0 : (0 : ℝ) ≤ p := by positivity
    have hq0 : (0 : ℝ) ≤ q := by positivity
    calc (p : ℝ) * Real.log 2 ≤ p * ((sv + 2 * su + eps : ℚ) : ℝ) := mul_le_mul_of_nonneg_left l2hi hp0
      _ < q * ((2 * sv + 3 * su - eps : ℚ) : ℝ) := h1r
      _ ≤ q * Real.log 3 := mul_le_mul_of_nonneg_left l3lo hq0
  have hP : (Q : ℝ) * (Real.log 3 + 1 / (3 * M)) < P * Real.log 2 := by
    have hQ0 : (0 : ℝ) ≤ Q := by positivity
    have hP0 : (0 : ℝ) ≤ P := by positivity
    calc (Q : ℝ) * (Real.log 3 + 1 / (3 * M))
        ≤ Q * (((2 * sv + 3 * su + eps : ℚ) : ℝ) + 1 / (3 * M)) :=
          mul_le_mul_of_nonneg_left (by linarith) hQ0
      _ < P * ((sv + 2 * su - eps : ℚ) : ℝ) := h2r
      _ ≤ P * Real.log 2 := mul_le_mul_of_nonneg_left l2lo hP0
  -- k p < A q  y  A Q < k P
  have c1 : k * p < A * q := by
    have : ((k * p : ℕ) : ℝ) * Real.log 2 < ((A * q : ℕ) : ℝ) * Real.log 2 := by
      push_cast; nlinarith
    exact_mod_cast lt_of_mul_lt_mul_right this hl2.le
  have c2 : A * Q < k * P := by
    have : ((A * Q : ℕ) : ℝ) * Real.log 2 < ((k * P : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      have hQ0 : (0 : ℝ) ≤ Q := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hB hQ0]
    exact_mod_cast lt_of_mul_lt_mul_right this hl2.le
  exact farey_mediant hdet c1 c2

end Collatz
