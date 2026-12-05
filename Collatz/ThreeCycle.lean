import Collatz.LaurentCycles

/-!
# No hay 3-ciclos (condicional a Laurent 2008): el "lema G3"

Mapa acelerado `Collatz.T`. Un **3-ciclo** tiene tres rachas impares (`k₁, k₂, k₃` pasos) y tres pares
(`l₁, l₂, l₃`). Simons y de Weger (2005) los descartan (y hasta 68 rachas) con formas lineales en logaritmos y reducción
de retículos; acá damos una prueba **elemental** derivada en este proyecto, con la cota de Laurent como única
hipótesis y `K ≥ 190 537` (`native_decide`).

## La prueba

Sean `X, Y, Z` los inicios de las rachas impares más uno, `Pᵢ = 2^{kᵢ+lᵢ}`, `Rᵢ = 3^{kᵢ}`, `bᵢ = Pᵢ − 2^{kᵢ}`.
Las rachas dan `P₁ Y = R₁ X + b₁`, `P₂ Z = R₂ Y + b₂`, `P₃ X = R₃ Z + b₃`, y con `D = P₁P₂P₃ − R₁R₂R₃`:

  `X D = R₂R₃ b₁ + R₃P₁ b₂ + P₁P₂ b₃`        (`identity`).

**Integralidad:** `2^{k₁} ∣ X` (porque `2^{k₁} (…) = 3^{k₁} X`), así que `X ≥ 2^{k₁}`. Con `bᵢ ≤ Pᵢ` y
`uᵢ = log (Rᵢ/Pᵢ)`:

  `log (D / P₁P₂P₃) ≤ log 3 − (k₁ log 2 − max (0, u₃, u₃ + u₂))`,

y lo mismo rotando. **El lema lineal** (`lp3`): si `uⱼ ≤ 0,6 · kⱼ log 2` y `u₁ + u₂ + u₃ ≤ 0`, alguno de los tres
paréntesis es `≥ (3/16) K log 2`. (Es un programa lineal: el óptimo es `25/129 ≈ 0,194 > 3/16`; `linarith` lo cierra en
los 27 casos.) Entonces `D / 2^{K+L} ≤ 3 · 2^{−3K/16}`: exponencialmente chico, y Laurent
(`|Λ| ≥ e^{−28 M²}`, con `M ≈ 20` para `K ≈ 2·10⁵`) no lo permite si `K ≥ 190 537`.

El mismo argumento con `m` rachas da un exponente `αₘ` (≈ 0,387, 0,196, 0,110, 0,065 para `m = 2, …, 5`;
`scripts/g3_lp.py`): con `K ≥ 190 537` y Laurent alcanza mientras `αₘ > 0,085`, o sea para `m ≤ 4`.
-/

namespace Collatz.ThreeCycle

open Collatz.TwoCycle Collatz.Laurent TerrasDensity

/-- Un 3-ciclo de `T` que empieza en el primer impar `n` de la primera racha impar. -/
def IsThreeCycle (n k₁ l₁ k₂ l₂ k₃ l₃ : ℕ) : Prop :=
  1 ≤ k₁ ∧ 1 ≤ l₁ ∧ 1 ≤ k₂ ∧ 1 ≤ l₂ ∧ 1 ≤ k₃ ∧ 1 ≤ l₃ ∧
  (∀ i < k₁, T^[i] n % 2 = 1) ∧ (∀ i < l₁, T^[k₁ + i] n % 2 = 0) ∧
  (∀ i < k₂, T^[k₁ + l₁ + i] n % 2 = 1) ∧ (∀ i < l₂, T^[k₁ + l₁ + k₂ + i] n % 2 = 0) ∧
  (∀ i < k₃, T^[k₁ + l₁ + k₂ + l₂ + i] n % 2 = 1) ∧
  (∀ i < l₃, T^[k₁ + l₁ + k₂ + l₂ + k₃ + i] n % 2 = 0) ∧
  T^[k₁ + l₁ + k₂ + l₂ + k₃ + l₃] n = n

/-! ## El lema lineal -/

/-- **El programa lineal.** Si `uⱼ ≤ 0,6 kⱼ` y `u₁ + u₂ + u₃ ≤ 0`, alguna racha `i` cumple
`kᵢ − max (0, u_{i−1}, u_{i−1} + u_{i−2}) ≥ (3/16) K`. -/
theorem lp3 {k₁ k₂ k₃ u₁ u₂ u₃ : ℝ} (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (_h₃ : 0 ≤ k₃)
    (hu₁ : u₁ ≤ 0.6 * k₁) (hu₂ : u₂ ≤ 0.6 * k₂) (hu₃ : u₃ ≤ 0.6 * k₃) (hs : u₁ + u₂ + u₃ ≤ 0) :
    (3 / 16 * (k₁ + k₂ + k₃) ≤ k₁ ∧ 3 / 16 * (k₁ + k₂ + k₃) ≤ k₁ - u₃ ∧
        3 / 16 * (k₁ + k₂ + k₃) ≤ k₁ - u₃ - u₂) ∨
      (3 / 16 * (k₁ + k₂ + k₃) ≤ k₂ ∧ 3 / 16 * (k₁ + k₂ + k₃) ≤ k₂ - u₁ ∧
        3 / 16 * (k₁ + k₂ + k₃) ≤ k₂ - u₁ - u₃) ∨
      (3 / 16 * (k₁ + k₂ + k₃) ≤ k₃ ∧ 3 / 16 * (k₁ + k₂ + k₃) ≤ k₃ - u₂ ∧
        3 / 16 * (k₁ + k₂ + k₃) ≤ k₃ - u₂ - u₁) := by
  by_contra h
  simp only [not_or, not_and_or, not_le] at h
  obtain ⟨a | a | a, b | b | b, c | c | c⟩ := h <;> linarith

/-! ## Las ecuaciones -/

theorem equations {n k₁ l₁ k₂ l₂ k₃ l₃ : ℕ} (H : IsThreeCycle n k₁ l₁ k₂ l₂ k₃ l₃) :
    2 ^ k₁ * (2 ^ l₁ * T^[k₁ + l₁] n + 1) = 3 ^ k₁ * (n + 1) ∧
    2 ^ k₂ * (2 ^ l₂ * T^[k₁ + l₁ + k₂ + l₂] n + 1) = 3 ^ k₂ * (T^[k₁ + l₁] n + 1) ∧
    2 ^ k₃ * (2 ^ l₃ * n + 1) = 3 ^ k₃ * (T^[k₁ + l₁ + k₂ + l₂] n + 1) := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, h4, h5, h6, hc⟩ := H
  refine ⟨run_eq n k₁ l₁ h1 h2, ?_, ?_⟩
  · have := run_eq (T^[k₁ + l₁] n) k₂ l₂ (fun i hi => by rw [iter_comm]; exact h3 i hi)
      (fun i hi => by rw [iter_comm, ← add_assoc]; exact h4 i hi)
    rwa [iter_comm, show k₁ + l₁ + (k₂ + l₂) = k₁ + l₁ + k₂ + l₂ by ring] at this
  · have := run_eq (T^[k₁ + l₁ + k₂ + l₂] n) k₃ l₃ (fun i hi => by rw [iter_comm]; exact h5 i hi)
      (fun i hi => by rw [iter_comm, ← add_assoc]; exact h6 i hi)
    rwa [iter_comm, show k₁ + l₁ + k₂ + l₂ + (k₃ + l₃) = k₁ + l₁ + k₂ + l₂ + k₃ + l₃ by ring, hc] at this

theorem K_ge_190537 {n k₁ l₁ k₂ l₂ k₃ l₃ : ℕ} (H : IsThreeCycle n k₁ l₁ k₂ l₂ k₃ l₃) (hne : n ≠ 1) :
    190537 ≤ k₁ + k₂ + k₃ := by
  obtain ⟨hk1, -, -, -, -, -, h1, h2, h3, h4, h5, h6, hc⟩ := H
  have hn : n % 2 = 1 := h1 0 hk1
  have hoc : oc n (k₁ + l₁ + k₂ + l₂ + k₃ + l₃) = k₁ + k₂ + k₃ := by
    rw [oc_add, oc_add, oc_add, oc_add, oc_add, oc_odd_run n k₁ h1,
      oc_even_run _ l₁ (fun i hi => by rw [iter_comm]; exact h2 i hi),
      oc_odd_run _ k₂ (fun i hi => by rw [iter_comm]; exact h3 i hi),
      oc_even_run _ l₂ (fun i hi => by rw [iter_comm]; exact h4 i hi),
      oc_odd_run _ k₃ (fun i hi => by rw [iter_comm]; exact h5 i hi),
      oc_even_run _ l₃ (fun i hi => by rw [iter_comm]; exact h6 i hi)]
    ring
  have hs := syracuse_oc hn (k₁ + l₁ + k₂ + l₂ + k₃ + l₃)
  rw [hoc, hc, oddPart_of_odd (Nat.odd_iff.mpr hn)] at hs
  exact syracuse_cycle_length_ge_190537 hn (by omega) hs hne

/-- Integralidad: el inicio de una racha impar de largo `k` es `≡ −1 (mod 2^k)`. -/
lemma two_pow_le {k l x y : ℕ} (e : 2 ^ k * (2 ^ l * y + 1) = 3 ^ k * (x + 1)) : 2 ^ k ≤ x + 1 := by
  have hd : 2 ^ k ∣ 3 ^ k * (x + 1) := ⟨_, e.symm⟩
  have hc : Nat.Coprime (2 ^ k) (3 ^ k) := Nat.Coprime.pow _ _ (by norm_num)
  exact Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hd)

/-! ## La cota por racha -/

/-- La identidad exacta del 3-ciclo, en forma real. -/
theorem identity {X Y Z P₁ P₂ P₃ R₁ R₂ R₃ b₁ b₂ b₃ : ℝ}
    (e1 : P₁ * Y = R₁ * X + b₁) (e2 : P₂ * Z = R₂ * Y + b₂) (e3 : P₃ * X = R₃ * Z + b₃) :
    X * (P₁ * P₂ * P₃ - R₁ * R₂ * R₃) = R₂ * R₃ * b₁ + R₃ * P₁ * b₂ + P₁ * P₂ * b₃ := by
  linear_combination (R₂ * R₃) * e1 + (R₃ * P₁) * e2 + (P₁ * P₂) * e3

/-- Una racha en forma real: `P Y' = R X + b` con `0 ≤ b ≤ P`, donde `X = x + 1`, `Y' = y + 1`. -/
lemma run_real {k l x y : ℕ} (hl : 1 ≤ l) (e : 2 ^ k * (2 ^ l * y + 1) = 3 ^ k * (x + 1)) :
    (2 : ℝ) ^ (k + l) * ((y : ℝ) + 1) = 3 ^ k * ((x : ℝ) + 1) + (2 ^ (k + l) - 2 ^ k) ∧
      0 < (2 : ℝ) ^ (k + l) - 2 ^ k ∧ (2 : ℝ) ^ (k + l) - 2 ^ k ≤ 2 ^ (k + l) := by
  have E : (2 : ℝ) ^ k * (2 ^ l * y + 1) = 3 ^ k * (x + 1) := by exact_mod_cast e
  have h2l : (2 : ℝ) ≤ 2 ^ l := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_add]; linear_combination E
  · rw [pow_add]; nlinarith
  · linarith

/-- `log (3/2) ≤ 0,6 log 2`, de `(3/2)⁵ < 2³`. -/
lemma log_three_halves : Real.log 3 - Real.log 2 ≤ 0.6 * Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ 5) ≤ Real.log ((2 : ℝ) ^ 8) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- `uᵢ = log (3^{k}/2^{k+l}) ≤ 0,6 · k log 2`. -/
lemma u_le (k l : ℕ) :
    Real.log ((3 : ℝ) ^ k / 2 ^ (k + l)) ≤ 0.6 * ((k : ℝ) * Real.log 2) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h := log_three_halves
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  nlinarith

/-- **La cota por racha.** Si `X ≥ 2^{k₁}` y `X D = R₂R₃ b₁ + R₃P₁ b₂ + P₁P₂ b₃` con `bᵢ ≤ Pᵢ`, entonces
`log (D/P₁P₂P₃) + k₁ log 2 ≤ log 3 + max (0, u₃, u₃ + u₂)`. -/
lemma run_bound {X D P₁ P₂ P₃ R₂ R₃ b₁ b₂ b₃ : ℝ} {k₁ : ℕ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hP₃ : 0 < P₃) (hR₂ : 0 < R₂) (hR₃ : 0 < R₃)
    (hb₁ : b₁ ≤ P₁) (hb₂ : b₂ ≤ P₂) (hb₃ : b₃ ≤ P₃) (hD : 0 < D) (hX : (2 : ℝ) ^ k₁ ≤ X)
    (hid : X * D = R₂ * R₃ * b₁ + R₃ * P₁ * b₂ + P₁ * P₂ * b₃) :
    Real.log (D / (P₁ * P₂ * P₃)) + k₁ * Real.log 2 ≤
      Real.log 3 + max 0 (max (Real.log (R₃ / P₃)) (Real.log (R₃ / P₃) + Real.log (R₂ / P₂))) := by
  set M := max 0 (max (Real.log (R₃ / P₃)) (Real.log (R₃ / P₃) + Real.log (R₂ / P₂)))
  have hM0 : 0 ≤ M := le_max_left _ _
  have hM3 : Real.log (R₃ / P₃) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM32 : Real.log (R₃ / P₃) + Real.log (R₂ / P₂) ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have e3 : R₃ / P₃ ≤ Real.exp M := by
    rw [← Real.exp_log (show 0 < R₃ / P₃ by positivity)]; exact Real.exp_le_exp.2 hM3
  have e32 : R₃ / P₃ * (R₂ / P₂) ≤ Real.exp M := by
    rw [← Real.exp_log (show 0 < R₃ / P₃ * (R₂ / P₂) by positivity),
      Real.log_mul (by positivity) (by positivity)]
    exact Real.exp_le_exp.2 hM32
  have e0 : 1 ≤ Real.exp M := Real.one_le_exp hM0
  set Q := P₁ * P₂ * P₃ with hQ
  have hQ0 : 0 < Q := by positivity
  -- 2^{k₁} D ≤ X D ≤ Q (1 + r₃ + r₃ r₂) ≤ 3 Q e^M
  have hsum : R₂ * R₃ * b₁ + R₃ * P₁ * b₂ + P₁ * P₂ * b₃ ≤ Q * (R₃ / P₃ * (R₂ / P₂) + R₃ / P₃ + 1) := by
    have : Q * (R₃ / P₃ * (R₂ / P₂) + R₃ / P₃ + 1) = R₂ * R₃ * P₁ + R₃ * P₁ * P₂ + P₁ * P₂ * P₃ := by
      rw [hQ]; field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hb₁ (show 0 ≤ R₂ * R₃ by positivity)
    have := mul_le_mul_of_nonneg_left hb₂ (show 0 ≤ R₃ * P₁ by positivity)
    have := mul_le_mul_of_nonneg_left hb₃ (show 0 ≤ P₁ * P₂ by positivity)
    linarith
  have h1 : (2 : ℝ) ^ k₁ * D ≤ 3 * Q * Real.exp M := by
    calc (2 : ℝ) ^ k₁ * D ≤ X * D := mul_le_mul_of_nonneg_right hX hD.le
      _ ≤ Q * (R₃ / P₃ * (R₂ / P₂) + R₃ / P₃ + 1) := hid ▸ hsum
      _ ≤ Q * (3 * Real.exp M) := by
          apply mul_le_mul_of_nonneg_left _ hQ0.le; linarith
      _ = 3 * Q * Real.exp M := by ring
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hD.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by norm_num) hQ0.ne', Real.log_exp, Real.log_pow] at h2
  rw [Real.log_div hD.ne' hQ0.ne']
  linarith

/-! ## El núcleo -/

/-- **Lema G3.** Para un 3-ciclo (racional, con la integralidad `2^{kᵢ} ∣ xᵢ + 1`), `D / 2^{K+L} ≤ 3 · 2^{−3K/16}`
en forma logarítmica, con `D = 2^{K+L} − 3^K > 0`. -/
theorem g3 {x y z k₁ l₁ k₂ l₂ k₃ l₃ : ℕ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃)
    (e1 : 2 ^ k₁ * (2 ^ l₁ * y + 1) = 3 ^ k₁ * (x + 1))
    (e2 : 2 ^ k₂ * (2 ^ l₂ * z + 1) = 3 ^ k₂ * (y + 1))
    (e3 : 2 ^ k₃ * (2 ^ l₃ * x + 1) = 3 ^ k₃ * (z + 1)) :
    0 < (2 : ℝ) ^ (k₁ + l₁) * 2 ^ (k₂ + l₂) * 2 ^ (k₃ + l₃) - 3 ^ k₁ * 3 ^ k₂ * 3 ^ k₃ ∧
    Real.log (((2 : ℝ) ^ (k₁ + l₁) * 2 ^ (k₂ + l₂) * 2 ^ (k₃ + l₃) - 3 ^ k₁ * 3 ^ k₂ * 3 ^ k₃) /
        ((2 : ℝ) ^ (k₁ + l₁) * 2 ^ (k₂ + l₂) * 2 ^ (k₃ + l₃))) ≤
      Real.log 3 - 3 / 16 * (((k₁ + k₂ + k₃ : ℕ) : ℝ) * Real.log 2) := by
  obtain ⟨E1, b1p, b1le⟩ := run_real hl₁ e1
  obtain ⟨E2, b2p, b2le⟩ := run_real hl₂ e2
  obtain ⟨E3, b3p, b3le⟩ := run_real hl₃ e3
  set P₁ : ℝ := 2 ^ (k₁ + l₁)
  set P₂ : ℝ := 2 ^ (k₂ + l₂)
  set P₃ : ℝ := 2 ^ (k₃ + l₃)
  set R₁ : ℝ := 3 ^ k₁
  set R₂ : ℝ := 3 ^ k₂
  set R₃ : ℝ := 3 ^ k₃
  set D := P₁ * P₂ * P₃ - R₁ * R₂ * R₃ with hDdef
  have hX : (2 : ℝ) ^ k₁ ≤ (x : ℝ) + 1 := by exact_mod_cast two_pow_le e1
  have hY : (2 : ℝ) ^ k₂ ≤ (y : ℝ) + 1 := by exact_mod_cast two_pow_le e2
  have hZ : (2 : ℝ) ^ k₃ ≤ (z : ℝ) + 1 := by exact_mod_cast two_pow_le e3
  have hP₁ : 0 < P₁ := by positivity
  have hP₂ : 0 < P₂ := by positivity
  have hP₃ : 0 < P₃ := by positivity
  have hR₁ : 0 < R₁ := by positivity
  have hR₂ : 0 < R₂ := by positivity
  have hR₃ : 0 < R₃ := by positivity
  have id1 := identity E1 E2 E3
  have id2 := identity E2 E3 E1
  have id3 := identity E3 E1 E2
  have hx0 : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hD : 0 < D := by
    have hpos : 0 < R₂ * R₃ * (P₁ - 2 ^ k₁) + R₃ * P₁ * (P₂ - 2 ^ k₂) + P₁ * P₂ * (P₃ - 2 ^ k₃) := by
      positivity
    rw [← id1] at hpos
    exact pos_of_mul_pos_right hpos hx0.le
  refine ⟨hD, ?_⟩
  -- las tres cotas por racha (con `D` escrito en el orden de cada rotación)
  have D2 : P₂ * P₃ * P₁ - R₂ * R₃ * R₁ = D := by rw [hDdef]; ring
  have D3 : P₃ * P₁ * P₂ - R₃ * R₁ * R₂ = D := by rw [hDdef]; ring
  have Q2 : P₂ * P₃ * P₁ = P₁ * P₂ * P₃ := by ring
  have Q3 : P₃ * P₁ * P₂ = P₁ * P₂ * P₃ := by ring
  rw [D2] at id2
  rw [D3] at id3
  have c1 := run_bound hP₁ hP₂ hP₃ hR₂ hR₃ b1le b2le b3le hD hX id1
  have c2 := run_bound hP₂ hP₃ hP₁ hR₃ hR₁ b2le b3le b1le hD hY id2
  have c3 := run_bound hP₃ hP₁ hP₂ hR₁ hR₂ b3le b1le b2le hD hZ id3
  rw [Q2] at c2
  rw [Q3] at c3
  -- el lema lineal con `κᵢ = kᵢ log 2`, `uᵢ = log (Rᵢ/Pᵢ)`
  set u₁ := Real.log (R₁ / P₁)
  set u₂ := Real.log (R₂ / P₂)
  set u₃ := Real.log (R₃ / P₃)
  have hu₁ : u₁ ≤ 0.6 * ((k₁ : ℝ) * Real.log 2) := u_le k₁ l₁
  have hu₂ : u₂ ≤ 0.6 * ((k₂ : ℝ) * Real.log 2) := u_le k₂ l₂
  have hu₃ : u₃ ≤ 0.6 * ((k₃ : ℝ) * Real.log 2) := u_le k₃ l₃
  have hs : u₁ + u₂ + u₃ ≤ 0 := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_nonpos (by positivity)
    rw [show R₁ / P₁ * (R₂ / P₂) * (R₃ / P₃) = (R₁ * R₂ * R₃) / (P₁ * P₂ * P₃) by field_simp]
    rw [div_le_one (by positivity)]; linarith
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hk₁ : (0 : ℝ) ≤ k₁ * Real.log 2 := by positivity
  have hk₂ : (0 : ℝ) ≤ k₂ * Real.log 2 := by positivity
  have hk₃ : (0 : ℝ) ≤ k₃ * Real.log 2 := by positivity
  have hK : (((k₁ + k₂ + k₃ : ℕ) : ℝ) * Real.log 2) =
      k₁ * Real.log 2 + k₂ * Real.log 2 + k₃ * Real.log 2 := by push_cast; ring
  rw [hK]
  have m1 : ∀ a b : ℝ, a ≤ max 0 (max a (a + b)) := fun a b => (le_max_left _ _).trans (le_max_right _ _)
  have m2 : ∀ a b : ℝ, a + b ≤ max 0 (max a (a + b)) := fun a b => (le_max_right _ _).trans (le_max_right _ _)
  have m0 : ∀ a b : ℝ, (0 : ℝ) ≤ max 0 (max a (a + b)) := fun a b => le_max_left _ _
  have mc : ∀ a b : ℝ, max 0 (max a (a + b)) = 0 ∨ max 0 (max a (a + b)) = a ∨
      max 0 (max a (a + b)) = a + b := by
    intro a b
    rcases le_total 0 (max a (a + b)) with h | h
    · rw [max_eq_right h]; rcases le_total a (a + b) with h' | h'
      · right; right; exact max_eq_right h'
      · right; left; exact max_eq_left h'
    · left; exact max_eq_left h
  rcases lp3 hk₁ hk₂ hk₃ hu₁ hu₂ hu₃ hs with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rcases mc u₃ u₂ with h | h | h <;> rw [h] at c1 <;> linarith
  · rcases mc u₁ u₃ with h | h | h <;> rw [h] at c2 <;> linarith
  · rcases mc u₂ u₁ with h | h | h <;> rw [h] at c3 <;> linarith

/-- G3 + Laurent + `K ≥ 190 537` ⇒ contradicción. -/
theorem core_laurent {x y z k₁ l₁ k₂ l₂ k₃ l₃ : ℕ} (hL : LaurentBound)
    (hK : 190537 ≤ k₁ + k₂ + k₃) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃)
    (e1 : 2 ^ k₁ * (2 ^ l₁ * y + 1) = 3 ^ k₁ * (x + 1))
    (e2 : 2 ^ k₂ * (2 ^ l₂ * z + 1) = 3 ^ k₂ * (y + 1))
    (e3 : 2 ^ k₃ * (2 ^ l₃ * x + 1) = 3 ^ k₃ * (z + 1)) : False := by
  obtain ⟨hD, hlog⟩ := g3 hl₁ hl₂ hl₃ e1 e2 e3
  set K := k₁ + k₂ + k₃ with hKdef
  set L := l₁ + l₂ + l₃ with hLdef
  have hQ : (2 : ℝ) ^ (k₁ + l₁) * 2 ^ (k₂ + l₂) * 2 ^ (k₃ + l₃) = 2 ^ (K + L) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hR : (3 : ℝ) ^ k₁ * 3 ^ k₂ * 3 ^ k₃ = 3 ^ K := by rw [← pow_add, ← pow_add]
  rw [hQ, hR] at hD hlog
  set Q : ℝ := 2 ^ (K + L)
  set D := Q - 3 ^ K with hDdef
  have hQ0 : 0 < Q := by positivity
  have hK' : (190537 : ℝ) ≤ K := by exact_mod_cast hK
  have hl2 : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  -- D/Q ≤ 1/2, así que 3^K ≥ Q/2
  have hDQ : D / Q ≤ 1 / 2 := by
    have h1 : Real.log (D / Q) ≤ Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]; nlinarith
    exact (Real.log_le_log_iff (by positivity) (by norm_num)).1 h1
  rw [div_le_iff₀ hQ0] at hDQ
  have h3K : Q / 2 ≤ 3 ^ K := by rw [hDdef] at hDQ; linarith
  -- K + L ≤ 2K
  have hLK : L ≤ K := by
    by_contra hcon; push Not at hcon
    have hbig : (2 : ℝ) ^ (2 * K + 1) ≤ Q := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (2 * K + 1) = 2 * 4 ^ K := by rw [pow_succ, pow_mul]; norm_num; ring
    have h34 : (3 : ℝ) ^ K < 4 ^ K := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith
  -- Λ = log (Q/3^K) ≤ Q/3^K − 1 = D/3^K ≤ 2 D/Q
  set u := K + L with hu
  have hΛeq : (u : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 = Real.log (Q / 3 ^ K) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hΛpos : 0 < Real.log (Q / 3 ^ K) := by
    apply Real.log_pos; rw [one_lt_div (by positivity)]; linarith
  have hΛle : Real.log (Q / 3 ^ K) ≤ 2 * (D / Q) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Q / 3 ^ K by positivity)
    have : Q / 3 ^ K - 1 = D / 3 ^ K := by rw [hDdef]; field_simp
    rw [this] at h
    have : D / 3 ^ K ≤ 2 * (D / Q) := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 * (D / Q) * 3 ^ K = D * (2 * 3 ^ K / Q) := by field_simp
      rw [this]
      have : 1 ≤ 2 * 3 ^ K / Q := by rw [le_div_iff₀ hQ0]; linarith
      nlinarith
    linarith
  have hb := hL u K (by omega) (by omega)
  rw [hΛeq, abs_of_pos hΛpos] at hb
  have hkr := key_real (u := u) hK (by omega) (by omega)
  -- −28 M² ≤ log Λ ≤ log 2 + log (D/Q) ≤ log 2 + log 3 − (3/16) K log 2
  have h1 : -(28 * lmax u ^ 2) ≤ Real.log (Real.log (Q / 3 ^ K)) := by
    rw [← Real.log_exp (-(28 * lmax u ^ 2))]
    exact Real.log_le_log (Real.exp_pos _) hb
  have h2 : Real.log (Real.log (Q / 3 ^ K)) ≤ Real.log 2 + Real.log (D / Q) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log hΛpos hΛle
  nlinarith

/-- **No hay 3-ciclos**, condicional sólo a la cota de Laurent (2008). Usa `native_decide` (`K ≥ 190 537`). -/
theorem no_three_cycle (hL : LaurentBound) {n k₁ l₁ k₂ l₂ k₃ l₃ : ℕ}
    (H : IsThreeCycle n k₁ l₁ k₂ l₂ k₃ l₃) (hne : n ≠ 1) : False := by
  have hK := K_ge_190537 H hne
  obtain ⟨e1, e2, e3⟩ := equations H
  obtain ⟨-, hl1, -, hl2, -, hl3, -⟩ := H
  exact core_laurent hL hK hl1 hl2 hl3 e1 e2 e3

end Collatz.ThreeCycle
