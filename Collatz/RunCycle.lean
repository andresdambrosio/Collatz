import Collatz.TwoCycle

/-!
# Ciclos por tramos (m-ciclos)

Mapa acelerado `Collatz.T`. Una órbita descripta como una lista de tramos `(k, l)`: `k ≥ 1` pasos impares seguidos de
`l ≥ 1` pasos pares. Ver `Ideas/ciclos_por_tramos.md`.

* `RunsFrom n rs m`: desde `n`, siguiendo los tramos `rs`, se llega a `m`.
* `cycle_eq`: `2^{K+L} m = 3^K n + S` con `3^K ≤ S + 2^K` (ecuación de la órbita).
* `prod_eq`: `∏ (1 + (1 − (2/3)^k)/nᵢ) = 2^{K+L} m / (3^K n)` (identidad por tramos, telescópica).
-/

namespace Collatz.RunCycle

open Collatz.TwoCycle

/-- Desde `n`, siguiendo los tramos `rs`, se llega a `m`. -/
def RunsFrom : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | n, [], m => n = m
  | n, (k, l) :: rs, m => 1 ≤ k ∧ 1 ≤ l ∧ (∀ i < k, T^[i] n % 2 = 1) ∧ (∀ i < l, T^[k + i] n % 2 = 0) ∧
      RunsFrom (T^[k + l] n) rs m

/-- Pasos impares totales. -/
def Ksum (rs : List (ℕ × ℕ)) : ℕ := (rs.map Prod.fst).sum
/-- Pasos pares totales. -/
def Lsum (rs : List (ℕ × ℕ)) : ℕ := (rs.map Prod.snd).sum

@[simp] lemma Ksum_cons (k l : ℕ) (rs) : Ksum ((k, l) :: rs) = k + Ksum rs := by simp [Ksum]
@[simp] lemma Lsum_cons (k l : ℕ) (rs) : Lsum ((k, l) :: rs) = l + Lsum rs := by simp [Lsum]
@[simp] lemma Ksum_nil : Ksum [] = 0 := rfl
@[simp] lemma Lsum_nil : Lsum [] = 0 := rfl

/-- Un tramo: `2^{k+l} n' = 3^k n + (3^k − 2^k)` en la forma `2^{k+l} n' + 2^k = 3^k (n + 1)`. -/
lemma run_step {n k l : ℕ} (ho : ∀ i < k, T^[i] n % 2 = 1) (he : ∀ i < l, T^[k + i] n % 2 = 0) :
    2 ^ (k + l) * T^[k + l] n + 2 ^ k = 3 ^ k * (n + 1) := by
  have := run_eq n k l ho he
  rw [pow_add]; linarith [this]

/-- **Ecuación de la órbita.** `2^{K+L} m = 3^K n + S` con `3^K ≤ S + 2^K`. -/
theorem cycle_eq : ∀ (rs : List (ℕ × ℕ)) (n m : ℕ), RunsFrom n rs m →
    ∃ S, 2 ^ (Ksum rs + Lsum rs) * m = 3 ^ Ksum rs * n + S ∧ 3 ^ Ksum rs ≤ S + 2 ^ Ksum rs
  | [], n, m, h => ⟨0, by simp [RunsFrom] at h; simp [h], by simp⟩
  | (k, l) :: rs, n, m, h => by
    obtain ⟨hk, hl, ho, he, hr⟩ := h
    obtain ⟨S', e', b'⟩ := cycle_eq rs _ m hr
    have hs := run_step ho he
    set n' := T^[k + l] n
    set K' := Ksum rs; set L' := Lsum rs
    -- S = 3^{K'}(3^k − 2^k) + 2^{k+l} S'
    have h32 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    refine ⟨3 ^ K' * (3 ^ k - 2 ^ k) + 2 ^ (k + l) * S', ?_, ?_⟩
    · simp only [Ksum_cons, Lsum_cons]
      have hn' : 2 ^ (k + l) * n' = 3 ^ k * n + (3 ^ k - 2 ^ k) := by
        have : 3 ^ k * (n + 1) = 3 ^ k * n + 3 ^ k := by ring
        omega
      calc 2 ^ (k + K' + (l + L')) * m = 2 ^ (k + l) * (2 ^ (K' + L') * m) := by
            rw [← mul_assoc, ← pow_add]; congr 2; omega
        _ = 2 ^ (k + l) * (3 ^ K' * n' + S') := by rw [e']
        _ = 3 ^ K' * (2 ^ (k + l) * n') + 2 ^ (k + l) * S' := by ring
        _ = 3 ^ K' * (3 ^ k * n + (3 ^ k - 2 ^ k)) + 2 ^ (k + l) * S' := by rw [hn']
        _ = 3 ^ (k + K') * n + (3 ^ K' * (3 ^ k - 2 ^ k) + 2 ^ (k + l) * S') := by rw [pow_add]; ring
    · simp only [Ksum_cons]
      have h2K : 2 ^ K' ≤ 3 ^ K' := Nat.pow_le_pow_left (by norm_num) K'
      have hkl : 2 ^ k ≤ 2 ^ (k + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : 2 ^ k * S' ≤ 2 ^ (k + l) * S' := Nat.mul_le_mul_right _ hkl
      zify [h32, h2K] at b' h1 ⊢
      rw [pow_add (3 : ℤ) k K', pow_add (2 : ℤ) k K']
      have h3 := mul_le_mul_of_nonneg_left b' (show (0 : ℤ) ≤ 2 ^ k by positivity)
      nlinarith [h1, h3]


/-! ## Identidad por tramos -/

/-- `∏ (1 + (1 − (2/3)^{kᵢ})/nᵢ)` a lo largo de los tramos. -/
noncomputable def prodRuns : ℕ → List (ℕ × ℕ) → ℝ
  | _, [] => 1
  | n, (k, l) :: rs => (1 + (1 - (2 / 3 : ℝ) ^ k) / n) * prodRuns (T^[k + l] n) rs

lemma iter_pos {n : ℕ} (hn : 0 < n) : ∀ j, 0 < T^[j] n
  | 0 => hn
  | j + 1 => by rw [Function.iterate_succ_apply']; exact T_pos (iter_pos hn j)

lemma factor_eq {n n' k l : ℕ} (hn : 0 < n) (hs : 2 ^ (k + l) * n' + 2 ^ k = 3 ^ k * (n + 1)) :
    (1 + (1 - (2 / 3 : ℝ) ^ k) / n) * (3 ^ k * n) = 2 ^ (k + l) * n' := by
  have hs' : (2 : ℝ) ^ (k + l) * n' + 2 ^ k = 3 ^ k * (n + 1) := by exact_mod_cast hs
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
  rw [div_pow]
  field_simp
  linarith [hs']

/-- **Identidad por tramos.** `prodRuns n rs · 3^K · n = 2^{K+L} · m`. -/
theorem prod_eq : ∀ (rs : List (ℕ × ℕ)) (n m : ℕ), 0 < n → RunsFrom n rs m →
    prodRuns n rs * (3 ^ Ksum rs * n) = 2 ^ (Ksum rs + Lsum rs) * m
  | [], n, m, _, h => by simp [RunsFrom] at h; simp [prodRuns, h]
  | (k, l) :: rs, n, m, hn, h => by
    obtain ⟨hk, hl, ho, he, hr⟩ := h
    have ih := prod_eq rs _ m (iter_pos hn _) hr
    have hf := factor_eq (n' := T^[k + l] n) hn (run_step ho he)
    simp only [prodRuns, Ksum_cons, Lsum_cons]
    calc (1 + (1 - (2 / 3 : ℝ) ^ k) / n) * prodRuns (T^[k + l] n) rs * (3 ^ (k + Ksum rs) * n)
        = ((1 + (1 - (2 / 3 : ℝ) ^ k) / n) * (3 ^ k * n)) * (prodRuns (T^[k + l] n) rs * 3 ^ Ksum rs) := by
          rw [pow_add]; ring
      _ = 2 ^ (k + l) * (prodRuns (T^[k + l] n) rs * (3 ^ Ksum rs * (T^[k + l] n : ℕ))) := by rw [hf]; ring
      _ = 2 ^ (k + l) * (2 ^ (Ksum rs + Lsum rs) * m) := by rw [ih]
      _ = 2 ^ (k + Ksum rs + (l + Lsum rs)) * m := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega

/-! ## Cotas -/

/-- Cota de cada factor por integralidad: `1 + (1 − (2/3)^k)/n ≤ 2^k/(2^k − 1)`. -/
noncomputable def tailBound : List (ℕ × ℕ) → ℝ
  | [] => 1
  | (k, _) :: rs => (2 : ℝ) ^ k / (2 ^ k - 1) * tailBound rs

lemma tailBound_ge_one : ∀ rs : List (ℕ × ℕ), (∀ p ∈ rs, 1 ≤ p.1) → 1 ≤ tailBound rs
  | [], _ => le_rfl
  | (k, l) :: rs, h => by
    simp only [tailBound]
    have hk : 1 ≤ k := h (k, l) (by simp)
    have h2 : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h1 : 1 ≤ (2 : ℝ) ^ k / (2 ^ k - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have := tailBound_ge_one rs (fun p hp => h p (by simp [hp]))
    nlinarith

lemma factor_le {n k l n' : ℕ} (hk : 1 ≤ k) (hs : 2 ^ (k + l) * n' + 2 ^ k = 3 ^ k * (n + 1)) :
    1 + (1 - (2 / 3 : ℝ) ^ k) / n ≤ (2 : ℝ) ^ k / (2 ^ k - 1) := by
  -- 2^k ∣ n + 1
  have hdvd : 2 ^ k ∣ 3 ^ k * (n + 1) := ⟨2 ^ l * n' + 1, by rw [← hs, pow_add]; ring⟩
  have hcop : Nat.Coprime (2 ^ k) (3 ^ k) := Nat.Coprime.pow _ _ (by norm_num)
  have hle := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvd)
  have hle' : (2 : ℝ) ^ k ≤ n + 1 := by exact_mod_cast hle
  have h2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hn : (1 : ℝ) ≤ n := by linarith
  have hq : 0 ≤ (2 / 3 : ℝ) ^ k := by positivity
  have hq1 : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [le_div_iff₀ (by linarith)]
  have : (1 - (2 / 3 : ℝ) ^ k) / n ≤ 1 / (2 ^ k - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hne : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
  have e : (1 + 1 / ((2 : ℝ) ^ k - 1)) * (2 ^ k - 1) = 2 ^ k := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 ^ k - 1 by linarith)]

theorem prodRuns_le : ∀ (rs : List (ℕ × ℕ)) (n m : ℕ), 0 < n → RunsFrom n rs m → prodRuns n rs ≤ tailBound rs
  | [], _, _, _, _ => le_rfl
  | (k, l) :: rs, n, m, hn, h => by
    obtain ⟨hk, hl, ho, he, hr⟩ := h
    simp only [prodRuns, tailBound]
    have h1 := factor_le (n' := T^[k + l] n) hk (run_step ho he)
    have h2 := prodRuns_le rs _ m (iter_pos hn _) hr
    have hp0 : 0 ≤ prodRuns (T^[k + l] n) rs := by
      have := prod_eq rs _ m (iter_pos hn _) hr
      have hpos : (0 : ℝ) < 3 ^ Ksum rs * (T^[k + l] n : ℕ) := by
        have := iter_pos hn (k + l); positivity
      by_contra hc; push Not at hc
      have : prodRuns (T^[k + l] n) rs * (3 ^ Ksum rs * (T^[k + l] n : ℕ)) < 0 := mul_neg_of_neg_of_pos hc hpos
      linarith [show (0 : ℝ) ≤ 2 ^ (Ksum rs + Lsum rs) * m by positivity]
    have hf0 : 0 ≤ 1 + (1 - (2 / 3 : ℝ) ^ k) / n := by
      have : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : 0 ≤ (1 - (2 / 3 : ℝ) ^ k) / n := div_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    exact mul_le_mul h1 h2 hp0 (by linarith [h1])


/-! ## El criterio -/

/-- **Criterio para m-ciclos** (condicional a Rhin). Todo ciclo de `T` descripto por los tramos `(k₁,l₁) :: rs` cumple
`(K+L)^{−14} · (1 − a·B/(1 − θ)) ≤ B − 1`, con `a = 1 − (2/3)^{k₁}`, `θ = (2/3)^K` y `B = ∏_{rs} 2^k/(2^k − 1)`.
Si todos los tramos de `rs` son largos, `B − 1` es chico y el factor de la izquierda es `≈ (2/3)^{k₁}`: eso fuerza a que
haya al menos dos tramos impares cortos (ver `Ideas/ciclos_por_tramos.md`). Para `rs` de un solo tramo es la base de
`TwoCycle.no_two_cycle`. -/
theorem criterion {H₀ n k₁ l₁ : ℕ} {rs : List (ℕ × ℕ)} (hR : Steiner.RhinBound H₀)
    (H : RunsFrom n ((k₁, l₁) :: rs) n)
    (hH : H₀ ≤ k₁ + Ksum rs + (l₁ + Lsum rs)) :
    (((k₁ + Ksum rs + (l₁ + Lsum rs) : ℕ) : ℝ) ^ 14)⁻¹ *
        (1 - (1 - (2 / 3 : ℝ) ^ k₁) * tailBound rs / (1 - (2 / 3 : ℝ) ^ (k₁ + Ksum rs)))
      ≤ tailBound rs - 1 := by
  set K := k₁ + Ksum rs with hK
  set L := l₁ + Lsum rs with hL
  obtain ⟨hk1, hl1, ho, he, hr⟩ := id H
  have hn1 : 1 ≤ n := by have := ho 0 hk1; simp only [Function.iterate_zero, id] at this; omega
  have hn0 : 0 < n := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  -- ecuación de la órbita
  obtain ⟨S, eS, bS⟩ := cycle_eq _ n n H
  simp only [Ksum_cons, Lsum_cons] at eS bS
  rw [← hK, ← hL] at eS
  rw [← hK] at bS
  have hKpos : 1 ≤ K := by omega
  have h32 : (2 : ℝ) ^ K < 3 ^ K := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have eSr : (2 : ℝ) ^ (K + L) * n = 3 ^ K * n + S := by exact_mod_cast eS
  have bSr : (3 : ℝ) ^ K ≤ S + 2 ^ K := by exact_mod_cast bS
  have h3K : (0 : ℝ) < 3 ^ K := by positivity
  set E : ℝ := 2 ^ (K + L) / 3 ^ K - 1 with hE
  set θ : ℝ := (2 / 3 : ℝ) ^ K with hθ
  have hθeq : θ = 2 ^ K / 3 ^ K := by rw [hθ, div_pow]
  have hθ1 : θ < 1 := by rw [hθeq, div_lt_one h3K]; exact h32
  -- n E ≥ 1 − θ
  have hnE : 1 - θ ≤ n * E := by
    rw [hθeq, hE]
    have : (n : ℝ) * (2 ^ (K + L) / 3 ^ K - 1) = S / 3 ^ K := by
      field_simp; linarith [eSr]
    rw [this, show (1 : ℝ) - 2 ^ K / 3 ^ K = (3 ^ K - 2 ^ K) / 3 ^ K by field_simp,
      div_le_div_iff_of_pos_right h3K]
    linarith
  have hEpos : 0 < E := by
    have : 0 < (n : ℝ) * E := by linarith
    exact pos_of_mul_pos_right this (by linarith)
  -- identidad: prodRuns = 1 + E
  have hp := prod_eq _ n n hn0 H
  simp only [Ksum_cons, Lsum_cons] at hp
  rw [← hK, ← hL] at hp
  have hprod : prodRuns n ((k₁, l₁) :: rs) = 1 + E := by
    rw [hE]
    have hden : (0 : ℝ) < 3 ^ K * n := by positivity
    field_simp
    have := hp
    nlinarith [this]
  simp only [prodRuns] at hprod
  set a : ℝ := 1 - (2 / 3 : ℝ) ^ k₁ with ha
  set B : ℝ := tailBound rs with hB
  have ha0 : 0 ≤ a := by
    have : (2 / 3 : ℝ) ^ k₁ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hB1 : 1 ≤ B := by
    apply tailBound_ge_one
    -- todos los tramos de rs tienen k ≥ 1
    clear hprod hp eS bS eSr bSr hnE
    have : ∀ (rs : List (ℕ × ℕ)) (n m : ℕ), RunsFrom n rs m → ∀ p ∈ rs, 1 ≤ p.1 := by
      intro rs
      induction rs with
      | nil => intro _ _ _ p hp; simp at hp
      | cons q rs ih =>
        intro n m h p hp
        obtain ⟨k, l⟩ := q
        obtain ⟨hk, -, -, -, hr⟩ := h
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hk
        · exact ih _ _ hr p hp
    exact this rs _ n hr
  have hPle := prodRuns_le rs _ n (iter_pos hn0 _) hr
  have hP0 : 0 ≤ prodRuns (T^[k₁ + l₁] n) rs := by
    have := prod_eq rs _ n (iter_pos hn0 _) hr
    have hpos : (0 : ℝ) < 3 ^ Ksum rs * (T^[k₁ + l₁] n : ℕ) := by
      have := iter_pos hn0 (k₁ + l₁); positivity
    by_contra hc; push Not at hc
    have : prodRuns (T^[k₁ + l₁] n) rs * (3 ^ Ksum rs * (T^[k₁ + l₁] n : ℕ)) < 0 := mul_neg_of_neg_of_pos hc hpos
    linarith [show (0 : ℝ) ≤ 2 ^ (Ksum rs + Lsum rs) * n by positivity]
  -- a/n ≤ a E/(1 − θ)
  have h1θ : 0 < 1 - θ := by linarith
  have han : a / n ≤ a * E / (1 - θ) := by
    rw [div_le_div_iff₀ (by linarith) h1θ]
    nlinarith [mul_le_mul_of_nonneg_left hnE ha0]
  -- 1 + E ≤ (1 + aE/(1−θ)) B
  have hmain : 1 + E ≤ (1 + a * E / (1 - θ)) * B := by
    rw [← hprod]
    have hf0 : 0 ≤ 1 + a / n := by have : 0 ≤ a / n := div_nonneg ha0 (by linarith); linarith
    calc (1 + a / n) * prodRuns (T^[k₁ + l₁] n) rs ≤ (1 + a / n) * B := mul_le_mul_of_nonneg_left hPle hf0
      _ ≤ (1 + a * E / (1 - θ)) * B := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hcrit : E * (1 - a * B / (1 - θ)) ≤ B - 1 := by
    have e : (1 + a * E / (1 - θ)) * B = B + E * (a * B / (1 - θ)) := by ring
    nlinarith [hmain, e]
  -- Rhin: (K+L)^{-14} ≤ Λ ≤ E
  set Λ : ℝ := ((K + L : ℕ) : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 with hΛ
  have hΛeq : Λ = Real.log (2 ^ (K + L) / 3 ^ K) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hΛle : Λ ≤ E := by
    rw [hΛeq, hE]; exact Real.log_le_sub_one_of_pos (by positivity)
  have hΛ0 : 0 ≤ Λ := by rw [hΛeq]; apply Real.log_nonneg; linarith
  have hr' := hR (K + L) K hH (by omega)
  rw [abs_of_nonneg hΛ0] at hr'
  set x : ℝ := ((K + L : ℕ) : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast (by omega : 1 ≤ K + L)
  have hx0 : (0 : ℝ) < x := by linarith
  have h14 : (x ^ 14)⁻¹ ≤ E := by
    have : x ^ (-(14 : ℝ)) ≤ x ^ (-(133 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_neg hx0.le, show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    linarith
  rcases le_or_gt 0 (1 - a * B / (1 - θ)) with hf | hf
  · calc (x ^ 14)⁻¹ * (1 - a * B / (1 - θ)) ≤ E * (1 - a * B / (1 - θ)) := mul_le_mul_of_nonneg_right h14 hf
      _ ≤ B - 1 := hcrit
  · have : (x ^ 14)⁻¹ * (1 - a * B / (1 - θ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hf.le
    linarith

end Collatz.RunCycle
