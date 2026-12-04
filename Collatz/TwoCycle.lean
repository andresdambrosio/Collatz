import Collatz.Steiner
import Collatz.Terras
import Collatz.CycleBound.Final

/-!
# No hay 2-ciclos (condicional a la cota de Rhin)

Mapa acelerado `Collatz.T`. Un **2-ciclo** es un ciclo con dos rachas impares (`k₁`, `k₂` pasos) y dos rachas pares
(`l₁`, `l₂`). Simons (2005) probó que no existen; acá damos una prueba **elemental** (derivada en este proyecto) que usa
como hipótesis explícita la cota de Rhin (`Steiner.RhinBound`, como en `Collatz/Steiner.lean`) y la cota incondicional
`K ≥ 15601` (`syracuse_cycle_length_ge_15601`).

## La prueba

Con `x = n₁`, `y = n₂` los inicios de las rachas impares, `P = 2^{k₁}`, `Q = 2^{k₂}`, `R = 3^{k₁}`, `S = 3^{k₂}`,
`U = 2^{l₁}`, `V = 2^{l₂}`, las rachas dan (`odd_run`, `even_run`)

  `P (U y + 1) = R (x + 1)`,   `Q (V x + 1) = S (y + 1)`.

Con `D = PQUV − RS = 2^{K+L} − 3^K`:
* `x D = RS + P (U (S − Q) − S)` (eliminando `y`), así que `x D ≥ RS` si `k₂ ≥ 2`;
* `D x y = R β x + α S y + α β` con `α = R − P`, `β = S − Q` (multiplicando las dos ecuaciones);
* `Q ∣ y + 1`, así que `y ≥ Q − 1`.
Juntando: `D (PQ − R) ≤ R² S`, o sea `2^{K+L}/3^K − 1 ≤ 3^{k₁}/(2^K − 3^{k₁})`. Con `k₁ ≤ k₂` eso es
`≲ (3/4)^{K/2}`: exponencialmente chico en `K`. Rhin dice `Λ = (K+L) log 2 − K log 3 ≥ (K+L)^{−13,3}`, y para
`K ≥ 1000` no hay solución (`three_pow_mul_poly_lt`). La simetría `(n₁, k₁, l₁) ↔ (n₂, k₂, l₂)` cubre `k₁ > k₂`.

(En términos de la órbita: `1 + E = ∏ (1 + 1/(3x))` y cada racha impar aporta exactamente `1 + (1 − (2/3)^{k})/n`.)
-/

namespace Collatz.TwoCycle

open TerrasDensity

/-- Un 2-ciclo de `T` que empieza en el primer impar `n` de la primera racha impar. -/
def IsTwoCycle (n k₁ l₁ k₂ l₂ : ℕ) : Prop :=
  1 ≤ k₁ ∧ 1 ≤ l₁ ∧ 1 ≤ k₂ ∧ 1 ≤ l₂ ∧
  (∀ i < k₁, T^[i] n % 2 = 1) ∧ (∀ i < l₁, T^[k₁ + i] n % 2 = 0) ∧
  (∀ i < k₂, T^[k₁ + l₁ + i] n % 2 = 1) ∧ (∀ i < l₂, T^[k₁ + l₁ + k₂ + i] n % 2 = 0) ∧
  T^[k₁ + l₁ + k₂ + l₂] n = n

/-! ## Las dos ecuaciones -/

lemma iter_comm (a b n : ℕ) : T^[a] (T^[b] n) = T^[b + a] n := by
  rw [← Function.iterate_add_apply, add_comm]

/-- Una racha impar seguida de una par: `2^k (2^l T^{k+l} m + 1) = 3^k (m + 1)`. -/
lemma run_eq (m k l : ℕ) (ho : ∀ i < k, T^[i] m % 2 = 1) (he : ∀ i < l, T^[k + i] m % 2 = 0) :
    2 ^ k * (2 ^ l * T^[k + l] m + 1) = 3 ^ k * (m + 1) := by
  have h1 := Steiner.odd_run m k ho
  have h2 := Steiner.even_run (T^[k] m) l (fun i hi => by rw [iter_comm]; exact he i hi)
  rw [iter_comm] at h2
  rw [h2]; exact h1

theorem equations {n k₁ l₁ k₂ l₂ : ℕ} (H : IsTwoCycle n k₁ l₁ k₂ l₂) :
    2 ^ k₁ * (2 ^ l₁ * T^[k₁ + l₁] n + 1) = 3 ^ k₁ * (n + 1) ∧
    2 ^ k₂ * (2 ^ l₂ * n + 1) = 3 ^ k₂ * (T^[k₁ + l₁] n + 1) := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, hc⟩ := H
  refine ⟨run_eq n k₁ l₁ h1 h2, ?_⟩
  have := run_eq (T^[k₁ + l₁] n) k₂ l₂ (fun i hi => by rw [iter_comm]; exact h3 i hi)
    (fun i hi => by rw [iter_comm, show k₁ + l₁ + (k₂ + i) = k₁ + l₁ + k₂ + i by omega]; exact h4 i hi)
  rw [iter_comm, show k₁ + l₁ + (k₂ + l₂) = k₁ + l₁ + k₂ + l₂ by omega, hc] at this
  exact this

/-! ## La desigualdad clave -/

lemma two_mul_two_pow_le (k : ℕ) (hk : 2 ≤ k) : 2 * 2 ^ k ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 2 * 2 ^ (k + 1) = 2 * (2 * 2 ^ k) := by ring
      _ ≤ 2 * 3 ^ k := by omega
      _ ≤ 3 ^ (k + 1) := by rw [pow_succ]; omega

set_option maxHeartbeats 1000000 in
/-- **Desigualdad clave** (aritmética pura). De las dos ecuaciones con `k₂ ≥ 2`, `l₁ ≥ 1`, `x ≥ 1`:
`(PQUV − RS) (PQ − R) ≤ R² S`. -/
theorem key_ineq {x y k₁ l₁ k₂ l₂ : ℕ} (hx : 1 ≤ x) (hk₂ : 2 ≤ k₂) (hl₁ : 1 ≤ l₁)
    (e1 : 2 ^ k₁ * (2 ^ l₁ * y + 1) = 3 ^ k₁ * (x + 1))
    (e2 : 2 ^ k₂ * (2 ^ l₂ * x + 1) = 3 ^ k₂ * (y + 1)) :
    ((2 : ℝ) ^ k₁ * 2 ^ k₂ * 2 ^ l₁ * 2 ^ l₂ - 3 ^ k₁ * 3 ^ k₂) * (2 ^ k₁ * 2 ^ k₂ - 3 ^ k₁)
      ≤ (3 : ℝ) ^ k₁ * 3 ^ k₁ * 3 ^ k₂ := by
  -- reales
  set P : ℝ := 2 ^ k₁; set Q : ℝ := 2 ^ k₂; set R : ℝ := 3 ^ k₁; set S : ℝ := 3 ^ k₂
  set U : ℝ := 2 ^ l₁; set V : ℝ := 2 ^ l₂
  have E1 : P * (U * y + 1) = R * (x + 1) := by simp only [P, U, R]; exact_mod_cast e1
  have E2 : Q * (V * x + 1) = S * (y + 1) := by simp only [Q, V, S]; exact_mod_cast e2
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hP : (0 : ℝ) < P := by positivity
  have hR : (0 : ℝ) < R := by positivity
  have hS : (0 : ℝ) < S := by positivity
  have hPR : P ≤ R := by simp only [P, R]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hQS : Q ≤ S := by simp only [Q, S]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hU2 : (2 : ℝ) ≤ U := by
    simp only [U]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l₁ := pow_le_pow_right₀ (by norm_num) hl₁
  have h2Q : 2 * Q ≤ S := by
    have := two_mul_two_pow_le k₂ hk₂
    simp only [Q, S]; exact_mod_cast this
  have hQ2 : (2 : ℝ) ≤ Q := by
    simp only [Q]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k₂ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hy : Q - 1 ≤ (y : ℝ) := by
    -- `2^{k₂} ∣ 3^{k₂} (y+1)`, coprimos ⇒ `2^{k₂} ∣ y + 1`
    have hdvd : 2 ^ k₂ ∣ 3 ^ k₂ * (y + 1) := ⟨_, e2.symm⟩
    have hcop : Nat.Coprime (2 ^ k₂) (3 ^ k₂) := Nat.Coprime.pow _ _ (by norm_num)
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvd)
    have : ((2 ^ k₂ : ℕ) : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by exact_mod_cast this
    simp only [Q]; push_cast at this; linarith
  set D : ℝ := P * Q * U * V - R * S with hD
  -- (a) x D = RS + P (U (S − Q) − S) ≥ RS
  have ha : (x : ℝ) * D = R * S + P * (U * (S - Q) - S) := by
    have : (x : ℝ) * D - (R * S + P * (U * (S - Q) - S)) = S * (P * (U * y + 1) - R * (x + 1))
        + P * U * (Q * (V * x + 1) - S * (y + 1)) := by simp only [D]; ring
    rw [E1, E2] at this; linarith
  have hX : 0 ≤ U * (S - Q) - S := by nlinarith
  have hxD : R * S ≤ x * D := by rw [ha]; nlinarith
  have hDpos : 0 < D := by
    by_contra hneg; push Not at hneg
    have : (x : ℝ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    nlinarith
  -- (b) D x y = R β x + α S y + α β
  set α := R - P; set β := S - Q
  have hb : D * x * y = R * β * x + α * S * y + α * β := by
    have h1 : P * U * y = R * x + α := by simp only [α]; linarith
    have h2 : Q * V * x = S * y + β := by simp only [β]; linarith
    have : P * Q * U * V * x * y = (R * x + α) * (S * y + β) := by rw [← h1, ← h2]; ring
    simp only [D]; nlinarith [this]
  have hα : 0 ≤ α := by simp only [α]; linarith
  have hβ : 0 ≤ β := by simp only [β]; linarith
  have hyp : (0 : ℝ) < y := by linarith
  have hxp : (0 : ℝ) < x := by linarith
  -- RS(Q−1) D ≤ R²Sβ + αS(Q−1)D + αβD
  have hmain : R * S * (Q - 1) * D ≤ R ^ 2 * S * β + α * S * (Q - 1) * D + α * β * D := by
    have hxy : (0 : ℝ) < x * y := mul_pos hxp hyp
    have t1 : R * S * (Q - 1) * (R * β * x) ≤ (R ^ 2 * S * β) * (x * y) := by
      have : R * S * (Q - 1) * (R * β * x) = (R ^ 2 * S * β * x) * (Q - 1) := by ring
      rw [this, show (R ^ 2 * S * β) * (x * y) = (R ^ 2 * S * β * x) * y by ring]
      exact mul_le_mul_of_nonneg_left hy (by positivity)
    have t2 : R * S * (Q - 1) * (α * S * y) ≤ (α * S * (Q - 1) * D) * (x * y) := by
      have : R * S * (Q - 1) * (α * S * y) = (R * S) * (α * S * (Q - 1) * y) := by ring
      rw [this, show (α * S * (Q - 1) * D) * (x * y) = (x * D) * (α * S * (Q - 1) * y) by ring]
      have hQ1 : 0 ≤ Q - 1 := by linarith
      exact mul_le_mul_of_nonneg_right hxD (by positivity)
    have t3 : R * S * (Q - 1) * (α * β) ≤ (α * β * D) * (x * y) := by
      have : (α * β * D) * (x * y) = (α * β) * ((x * D) * y) := by ring
      rw [this, show R * S * (Q - 1) * (α * β) = (α * β) * (R * S * (Q - 1)) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hxD hy (by linarith) (by nlinarith)
    have hsum : R * S * (Q - 1) * D * (x * y) ≤
        (R ^ 2 * S * β + α * S * (Q - 1) * D + α * β * D) * (x * y) := by
      have : R * S * (Q - 1) * D * (x * y) = R * S * (Q - 1) * (D * x * y) := by ring
      rw [this, hb]
      calc R * S * (Q - 1) * (R * β * x + α * S * y + α * β)
          = R * S * (Q - 1) * (R * β * x) + R * S * (Q - 1) * (α * S * y) + R * S * (Q - 1) * (α * β) := by ring
        _ ≤ (R ^ 2 * S * β) * (x * y) + (α * S * (Q - 1) * D) * (x * y) + (α * β * D) * (x * y) :=
            add_le_add (add_le_add t1 t2) t3
        _ = _ := by ring
    exact le_of_mul_le_mul_right hsum hxy
  -- reordenar: D (S (PQ − R) + Q α) ≤ R² S β ≤ R² S²
  have hre : D * (S * (P * Q - R) + Q * α) ≤ R ^ 2 * S * β := by
    have : R * S * (Q - 1) - α * S * (Q - 1) - α * β = S * (P * Q - R) + Q * α := by
      simp only [α, β]; ring
    have h2 : D * (R * S * (Q - 1) - α * S * (Q - 1) - α * β) = D * (S * (P * Q - R) + Q * α) := by
      rw [this]
    have h3 : D * (R * S * (Q - 1) - α * S * (Q - 1) - α * β)
        = R * S * (Q - 1) * D - (α * S * (Q - 1) * D + α * β * D) := by ring
    linarith
  have hfin : D * (P * Q - R) * S ≤ R ^ 2 * S * S := by
    have hQα : 0 ≤ D * (Q * α) := by positivity
    have hβS : β ≤ S := by simp only [β]; linarith
    have e : D * (S * (P * Q - R) + Q * α) = D * (P * Q - R) * S + D * (Q * α) := by ring
    have := mul_le_mul_of_nonneg_left hβS (show 0 ≤ R ^ 2 * S by positivity)
    linarith
  calc ((2 : ℝ) ^ k₁ * 2 ^ k₂ * 2 ^ l₁ * 2 ^ l₂ - 3 ^ k₁ * 3 ^ k₂) * (2 ^ k₁ * 2 ^ k₂ - 3 ^ k₁)
      = D * (P * Q - R) := by simp only [D, P, Q, R, S, U, V]
    _ ≤ R ^ 2 * S := le_of_mul_le_mul_right hfin hS
    _ = (3 : ℝ) ^ k₁ * 3 ^ k₁ * 3 ^ k₂ := by simp only [R, S]; ring


/-! ## `K ≥ 15601`: el 2-ciclo es un ciclo de Syracuse de `K` pasos -/

/-- Versión con conteo explícito de `exists_syracuse_eq_oddPart_T`: Syracuse avanza exactamente en los pasos impares. -/
theorem syracuse_oc {n : ℕ} (hn : n % 2 = 1) : ∀ s, syracuse^[oc n s] n = oddPart (T^[s] n) := by
  intro s
  induction s with
  | zero => simp [oc, oddPart_of_odd (Nat.odd_iff.mpr hn)]
  | succ s ih =>
    have hpos : 0 < T^[s] n := by
      clear ih
      induction s with
      | zero => simp; omega
      | succ s ih => rw [Function.iterate_succ_apply']; exact T_pos ih
    simp only [oc]
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (T^[s] n) with he | ho
    · rw [he, add_zero, ih, T_of_even he, oddPart_half he hpos]
    · rw [ho, Function.iterate_succ_apply', ih, T_of_odd ho, oddPart_of_odd (Nat.odd_iff.mpr ho)]
      have h2 : (3 * T^[s] n + 1) % 2 = 0 := by omega
      rw [oddPart_half h2 (by omega)]
      rfl

lemma oc_add (n a : ℕ) : ∀ b, oc n (a + b) = oc n a + oc (T^[a] n) b
  | 0 => by simp [oc]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [oc]
    rw [oc_add n a b, iter_comm]
    ring_nf

lemma oc_odd_run (m : ℕ) : ∀ b, (∀ i < b, T^[i] m % 2 = 1) → oc m b = b
  | 0, _ => rfl
  | b + 1, h => by simp only [oc]; rw [oc_odd_run m b (fun i hi => h i (by omega)), h b (by omega)]

lemma oc_even_run (m : ℕ) : ∀ b, (∀ i < b, T^[i] m % 2 = 0) → oc m b = 0
  | 0, _ => rfl
  | b + 1, h => by simp only [oc]; rw [oc_even_run m b (fun i hi => h i (by omega)), h b (by omega)]

theorem K_ge {n k₁ l₁ k₂ l₂ : ℕ} (H : IsTwoCycle n k₁ l₁ k₂ l₂) (hne : n ≠ 1) : 15601 ≤ k₁ + k₂ := by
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
  exact syracuse_cycle_length_ge_15601 hn (by omega) hs hne

/-! ## `(4/3)^K` le gana a `((2K)^14 + 1)^2` -/

lemma poly_step_abstract {c d a b t u : ℕ} (hc0 : 0 < c) (hcd : 3 * (d * d) ≤ 4 * (c * c))
    (hab : c * b ≤ d * a) (ih : t * (a * a) < u) : 3 * t * (b * b) < 4 * u := by
  have h1 : (c * b) * (c * b) ≤ (d * a) * (d * a) := Nat.mul_le_mul hab hab
  have key : c * c * (3 * t * (b * b)) < c * c * (4 * u) := by
    calc c * c * (3 * t * (b * b)) = 3 * t * ((c * b) * (c * b)) := by ring
      _ ≤ 3 * t * ((d * a) * (d * a)) := Nat.mul_le_mul_left _ h1
      _ = (3 * (d * d)) * (t * (a * a)) := by ring
      _ ≤ (4 * (c * c)) * (t * (a * a)) := Nat.mul_le_mul_right _ hcd
      _ < (4 * (c * c)) * u := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = c * c * (4 * u) := by ring
  exact Nat.lt_of_mul_lt_mul_left key

lemma step_ratio (K : ℕ) (hK : 1000 ≤ K) :
    1000 ^ 14 * ((2 * (K + 1)) ^ 14 + 1) ≤ 1001 ^ 14 * ((2 * K) ^ 14 + 1) := by
  have h : 1000 ^ 14 * (2 * (K + 1)) ^ 14 ≤ 1001 ^ 14 * (2 * K) ^ 14 := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by omega) 14
  have : (1000 : ℕ) ^ 14 ≤ 1001 ^ 14 := Nat.pow_le_pow_left (by norm_num) 14
  calc 1000 ^ 14 * ((2 * (K + 1)) ^ 14 + 1) = 1000 ^ 14 * (2 * (K + 1)) ^ 14 + 1000 ^ 14 := by ring
    _ ≤ 1001 ^ 14 * (2 * K) ^ 14 + 1001 ^ 14 := Nat.add_le_add h this
    _ = 1001 ^ 14 * ((2 * K) ^ 14 + 1) := by ring

theorem three_pow_mul_poly_lt : ∀ K, 1000 ≤ K → 3 ^ K * ((2 * K) ^ 14 + 1) ^ 2 < 4 ^ K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => decide +kernel
  | succ K hK ih =>
    rw [sq] at ih ⊢
    rw [show 3 ^ (K + 1) = 3 * 3 ^ K by ring, show 4 ^ (K + 1) = 4 * 4 ^ K by ring]
    exact poly_step_abstract (c := 1000 ^ 14) (d := 1001 ^ 14) (by positivity) (by norm_num)
      (step_ratio K hK) ih

/-! ## El teorema -/

/-- Núcleo: con las dos ecuaciones, `k₁ ≤ k₂`, `K ≥ 1000` y Rhin, contradicción. -/
theorem core {H₀ x y k₁ l₁ k₂ l₂ : ℕ} (hH : H₀ ≤ 1000) (hR : Steiner.RhinBound H₀) (hx : 1 ≤ x)
    (hk : k₁ ≤ k₂) (hK : 1000 ≤ k₁ + k₂) (hl₁ : 1 ≤ l₁)
    (e1 : 2 ^ k₁ * (2 ^ l₁ * y + 1) = 3 ^ k₁ * (x + 1))
    (e2 : 2 ^ k₂ * (2 ^ l₂ * x + 1) = 3 ^ k₂ * (y + 1)) : False := by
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
  -- Rhin
  have hr := hR (K + L) K (by omega) (by omega)
  set xr : ℝ := ((K + L : ℕ) : ℝ) with hxr
  have hx1 : (1 : ℝ) ≤ xr := by rw [hxr]; exact_mod_cast (by omega : 1 ≤ K + L)
  have hx0 : (0 : ℝ) < xr := by linarith
  have h14 : (xr ^ 14)⁻¹ ≤ |Λ| := by
    have : xr ^ (-(14 : ℝ)) ≤ xr ^ (-(133 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_neg hx0.le, show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    linarith
  -- Λ > 0 no hace falta: |Λ| ≤ max; usamos Λ ≥ |Λ| vía Λ ≥ 0?  Probamos Λ ≥ 0 por la desigualdad de Rhin y Λ ≤ ...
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
  rw [abs_of_nonneg hΛpos] at h14
  -- (K+L)^{-14} ≤ 3^{k₁}/(2^K − 3^{k₁})  ⇒  2^K ≤ 3^{k₁} ((K+L)^{14} + 1)
  have hchain : (xr ^ 14)⁻¹ ≤ 3 ^ k₁ / (2 ^ K - 3 ^ k₁) := h14.trans (hΛle.trans hDle)
  have hpos14 : (0 : ℝ) < xr ^ 14 := by positivity
  rw [inv_le_iff_one_le_mul₀ hpos14, div_mul_eq_mul_div, le_div_iff₀ hden, one_mul] at hchain
  -- 2^K ≤ 3^{k₁} (x^14 + 1)
  have hnat : 2 ^ K ≤ 3 ^ k₁ * ((K + L) ^ 14 + 1) := by
    have : ((2 ^ K : ℕ) : ℝ) ≤ ((3 ^ k₁ * ((K + L) ^ 14 + 1) : ℕ) : ℝ) := by
      push_cast; rw [hxr] at hchain; push_cast at hchain; nlinarith
    exact_mod_cast this
  -- cuadrado: 4^K ≤ 9^{k₁} (…)^2 ≤ 3^K ((2K)^14 + 1)^2, contra `three_pow_mul_poly_lt`
  have hsq := Nat.pow_le_pow_left hnat 2
  have h4K : (2 ^ K) ^ 2 = 4 ^ K := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h9 : (3 ^ k₁) ^ 2 ≤ 3 ^ K := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpoly : (K + L) ^ 14 + 1 ≤ (2 * K) ^ 14 + 1 := by
    have := Nat.pow_le_pow_left (show K + L ≤ 2 * K by omega) 14; omega
  have := three_pow_mul_poly_lt K hK
  rw [h4K, mul_pow] at hsq
  have : (3 ^ k₁) ^ 2 * ((K + L) ^ 14 + 1) ^ 2 ≤ 3 ^ K * ((2 * K) ^ 14 + 1) ^ 2 :=
    Nat.mul_le_mul h9 (Nat.pow_le_pow_left hpoly 2)
  omega

/-- **No hay 2-ciclos no triviales** (Simons 2005), condicional a la cota de Rhin como hipótesis explícita.
Prueba elemental: `key_ineq` + `K ≥ 15601` + Rhin. -/
theorem no_two_cycle {H₀ : ℕ} (hH : H₀ ≤ 1000) (hR : Steiner.RhinBound H₀) {n k₁ l₁ k₂ l₂ : ℕ}
    (H : IsTwoCycle n k₁ l₁ k₂ l₂) (hne : n ≠ 1) : False := by
  have hK := K_ge H hne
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
  · exact core hH hR hn hk (by omega) hl1 e1 e2
  · exact core hH hR hy hk (by omega) hl2 e2 e1

end Collatz.TwoCycle
