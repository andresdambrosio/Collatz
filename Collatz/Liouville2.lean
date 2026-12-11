import Collatz.Forge.Basic

/-!
# Liouville 2-ádico: una órbita entera no sigue mucho tiempo la palabra de un ciclo racional

Ronda 20, candidata `g1-t1` del motor de exploración (`Ideas/explorador.md`). Mapa acelerado `Collatz.T`
(`n/2` o `(3n+1)/2`).

Si las primeras `p·j` paridades de la órbita de `n` son un bloque `V` de largo `p` (con `k` pasos impares) repetido
`j` veces, y `n` no es un punto periódico de período `p` (`T^[p] n ≠ n`), entonces
`2^(p·j) · 2^k ≤ 2^p · 3^k · (n + 1)`, o sea `2^(p(j−1)) ≤ (3/2)^k (n + 1)`.

Idea: el bloque actúa como el mapa afín `m ↦ (3^k m + a)/2^p`, cuyo punto fijo es el racional `a/(2^p − 3^k)` (el
ciclo racional de palabra `V^∞`). Con `Y = (2^p − 3^k) m − a`, cada bloque multiplica `Y` por `3^k/2^p`; después de
`j` bloques enteros, `2^(pj) ∣ Y₀`, y `Y₀ ≠ 0` salvo que `n` sea ese punto fijo. Es el argumento de Liouville
(la órbita es una aproximación 2-ádica demasiado buena de un racional), sin salir de ℤ.
-/

namespace Collatz.Liouville2

open Collatz

/-- Paridades de la órbita de `n`. -/
def par (n : ℕ) (i : ℕ) : ℕ := T^[i] n % 2

/-- Constantes del bloque de paridades `f 0, …, f (p−1)`: `(k, a)` con `2^p · T^p(m) = 3^k · m + a`. -/
def coef (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 => if f i = 1 then ((coef f i).1 + 1, 3 * (coef f i).2 + 2 ^ i) else coef f i

lemma coef_congr {f g : ℕ → ℕ} : ∀ p, (∀ i < p, f i = g i) → coef f p = coef g p
  | 0, _ => rfl
  | p + 1, h => by
    simp only [coef, h p (Nat.lt_succ_self p), coef_congr p (fun i hi => h i (Nat.lt_succ_of_lt hi))]

lemma two_mul_T (x : ℕ) : 2 * T x = if x % 2 = 1 then 3 * x + 1 else x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [T_of_even h]; simp [h]; omega
  · rw [T_of_odd h]; simp [h]; omega

/-- La fórmula del bloque: `2^p · T^p(m) = 3^k · m + a`. -/
theorem iter_formula (m : ℕ) : ∀ p, 2 ^ p * T^[p] m = 3 ^ (coef (par m) p).1 * m + (coef (par m) p).2
  | 0 => by simp [coef]
  | p + 1 => by
    have ih := iter_formula m p
    have hT := two_mul_T (T^[p] m)
    rw [Function.iterate_succ_apply', pow_succ]
    simp only [coef] at ih ⊢
    by_cases h : par m p = 1
    · have h' : T^[p] m % 2 = 1 := h
      rw [if_pos h'] at hT; rw [if_pos h]
      calc 2 ^ p * 2 * T (T^[p] m) = 2 ^ p * (2 * T (T^[p] m)) := by ring
        _ = 3 * (2 ^ p * T^[p] m) + 2 ^ p := by rw [hT]; ring
        _ = _ := by rw [ih]; ring
    · have h' : ¬ T^[p] m % 2 = 1 := h
      rw [if_neg h'] at hT; rw [if_neg h]
      calc 2 ^ p * 2 * T (T^[p] m) = 2 ^ p * (2 * T (T^[p] m)) := by ring
        _ = _ := by rw [hT, ih]

/-- Cota de la constante: `a · 2^k + 2^p · 2^k ≤ 2^p · 3^k` (o sea `a ≤ 2^(p−k)(3^k − 2^k)`). -/
theorem coef_bound (f : ℕ → ℕ) : ∀ p,
    (coef f p).2 * 2 ^ (coef f p).1 + 2 ^ p * 2 ^ (coef f p).1 ≤ 2 ^ p * 3 ^ (coef f p).1
  | 0 => by simp [coef]
  | p + 1 => by
    have ih := coef_bound f p
    simp only [coef]
    split_ifs
    · simp only [pow_succ]; nlinarith [ih]
    · simp only [pow_succ]; nlinarith [ih, Nat.zero_le ((coef f p).2 * 2 ^ (coef f p).1)]

/-- `k ≤ p`. -/
theorem coef_fst_le (f : ℕ → ℕ) : ∀ p, (coef f p).1 ≤ p
  | 0 => le_rfl
  | p + 1 => by
    have := coef_fst_le f p
    simp only [coef]; split_ifs <;> simp <;> omega

/-- El lema afín: si `2^p y_{i+1} = 3^k y_i + a` para `i < j`, entonces `2^(pj) ∣ (2^p − 3^k) y₀ − a`. -/
theorem affine_dvd (p k : ℕ) (a : ℤ) (y : ℕ → ℤ) :
    ∀ j, (∀ i < j, 2 ^ p * y (i + 1) = 3 ^ k * y i + a) →
      (2 : ℤ) ^ (p * j) * ((2 ^ p - 3 ^ k) * y j - a) = 3 ^ (k * j) * ((2 ^ p - 3 ^ k) * y 0 - a)
  | 0, _ => by simp
  | j + 1, h => by
    have ih := affine_dvd p k a y j (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hj := h j (Nat.lt_succ_self j)
    have key : (2 : ℤ) ^ p * ((2 ^ p - 3 ^ k) * y (j + 1) - a) = 3 ^ k * ((2 ^ p - 3 ^ k) * y j - a) := by
      linear_combination (2 ^ p - 3 ^ k : ℤ) * hj
    calc (2 : ℤ) ^ (p * (j + 1)) * ((2 ^ p - 3 ^ k) * y (j + 1) - a)
        = 2 ^ (p * j) * (2 ^ p * ((2 ^ p - 3 ^ k) * y (j + 1) - a)) := by ring
      _ = 3 ^ k * (2 ^ (p * j) * ((2 ^ p - 3 ^ k) * y j - a)) := by rw [key]; ring
      _ = _ := by rw [ih]; ring

theorem two_pow_dvd (p k j : ℕ) (a : ℤ) (y : ℕ → ℤ) (h : ∀ i < j, 2 ^ p * y (i + 1) = 3 ^ k * y i + a) :
    (2 : ℤ) ^ (p * j) ∣ (2 ^ p - 3 ^ k) * y 0 - a := by
  have e := affine_dvd p k a y j h
  have hd : (2 : ℤ) ^ (p * j) ∣ 3 ^ (k * j) * ((2 ^ p - 3 ^ k) * y 0 - a) := ⟨_, e.symm⟩
  have hc : IsCoprime ((2 : ℤ) ^ (p * j)) (3 ^ (k * j)) := by
    apply IsCoprime.pow; rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  exact hc.dvd_of_dvd_mul_left hd

/-- Los bloques de la órbita: si las primeras `p·j` paridades repiten el bloque inicial, cada bloque
`T^[i·p] n ↦ T^[(i+1)·p] n` (con `i < j`) es el mismo mapa afín. -/
theorem block_eq {n p j : ℕ} (hper : ∀ i < p * j, par n i = par n (i % p)) {i : ℕ} (hi : i < j) :
    2 ^ p * T^[(i + 1) * p] n = 3 ^ (coef (par n) p).1 * T^[i * p] n + (coef (par n) p).2 := by
  have hf := iter_formula (T^[i * p] n) p
  have hc : coef (par (T^[i * p] n)) p = coef (par n) p := by
    apply coef_congr
    intro r hr
    simp only [par]
    rw [← Function.iterate_add_apply]
    have h1 := hper (r + i * p) (by nlinarith)
    simp only [par] at h1
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [hc, ← Function.iterate_add_apply] at hf
  rw [show (i + 1) * p = p + i * p by ring]
  exact hf

/-- **Liouville 2-ádico.** Si las primeras `p·j` paridades de `n` son un bloque de largo `p` (con `k` pasos impares)
repetido `j` veces, y `T^[p] n ≠ n`, entonces `2^(p·j) · 2^k ≤ 2^p · 3^k · (n + 1)`. -/
theorem liouville {n p j : ℕ} (hj : 1 ≤ j) (hper : ∀ i < p * j, par n i = par n (i % p))
    (hne : T^[p] n ≠ n) :
    2 ^ (p * j) * 2 ^ (coef (par n) p).1 ≤ 2 ^ p * 3 ^ (coef (par n) p).1 * (n + 1) := by
  set k := (coef (par n) p).1 with hk
  set a := (coef (par n) p).2 with ha
  have hblk : ∀ i < j, (2 : ℤ) ^ p * ((T^[(i + 1) * p] n : ℕ) : ℤ) = 3 ^ k * ((T^[i * p] n : ℕ) : ℤ) + a := by
    intro i hi; exact_mod_cast block_eq hper hi
  have hdvd := two_pow_dvd p k j (a : ℤ) (fun i => ((T^[i * p] n : ℕ) : ℤ)) hblk
  simp only [zero_mul, Function.iterate_zero, id] at hdvd
  -- Y₀ ≠ 0: si (2^p − 3^k) n = a, el primer bloque da T^p n = n
  have hY : (2 ^ p - 3 ^ k : ℤ) * n - a ≠ 0 := by
    intro h0
    have h1 := hblk 0 (by omega)
    simp only [zero_add, one_mul, zero_mul, Function.iterate_zero, id] at h1
    apply hne
    have : (2 : ℤ) ^ p * ((T^[p] n : ℕ) : ℤ) = 2 ^ p * (n : ℤ) := by linear_combination h1 - h0
    have h2 : ((T^[p] n : ℕ) : ℤ) = n := mul_left_cancel₀ (by positivity) this
    exact_mod_cast h2
  have hle := Int.le_of_dvd (abs_pos.mpr hY) ((dvd_abs _ _).mpr hdvd)
  -- |Y₀| · 2^k ≤ 2^p 3^k (n+1)
  have hb := coef_bound (par n) p
  have hkp := coef_fst_le (par n) p
  have h23 : 2 ^ p * 2 ^ k ≤ 2 ^ p * 3 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) k)
  have h32 : 3 ^ k * 2 ^ k ≤ 2 ^ p * 3 ^ k := by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hkp)
  have habs : |(2 ^ p - 3 ^ k : ℤ) * n - a| * 2 ^ k ≤ (2 ^ p * 3 ^ k * (n + 1) : ℕ) := by
    have e2 : |(2 ^ p - 3 ^ k : ℤ) * n - a| ≤ max (2 ^ p) (3 ^ k) * n + a := by
      rw [abs_le]; constructor
      · nlinarith [le_max_left ((2 : ℤ) ^ p) (3 ^ k), le_max_right ((2 : ℤ) ^ p) (3 ^ k),
          Nat.zero_le n, Nat.zero_le a, (by positivity : (0 : ℤ) ≤ 2 ^ p), (by positivity : (0 : ℤ) ≤ 3 ^ k)]
      · nlinarith [le_max_left ((2 : ℤ) ^ p) (3 ^ k), le_max_right ((2 : ℤ) ^ p) (3 ^ k),
          Nat.zero_le n, Nat.zero_le a, (by positivity : (0 : ℤ) ≤ 2 ^ p), (by positivity : (0 : ℤ) ≤ 3 ^ k)]
    have hmax : max ((2 : ℤ) ^ p) (3 ^ k) * 2 ^ k ≤ 2 ^ p * 3 ^ k := by
      rcases le_total ((2 : ℤ) ^ p) (3 ^ k) with h | h
      · rw [max_eq_right h]; exact_mod_cast h32
      · rw [max_eq_left h]; exact_mod_cast h23
    have hb' : (a : ℤ) * 2 ^ k + 2 ^ p * 2 ^ k ≤ 2 ^ p * 3 ^ k := by exact_mod_cast hb
    push_cast
    have h2k : (0 : ℤ) ≤ 2 ^ k := by positivity
    have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
    have hpp : (0 : ℤ) ≤ 2 ^ p * 2 ^ k := by positivity
    calc |(2 ^ p - 3 ^ k : ℤ) * n - a| * 2 ^ k ≤ (max (2 ^ p) (3 ^ k) * n + a) * 2 ^ k :=
          mul_le_mul_of_nonneg_right e2 h2k
      _ = n * (max (2 ^ p) (3 ^ k) * 2 ^ k) + a * 2 ^ k := by ring
      _ ≤ n * (2 ^ p * 3 ^ k) + 2 ^ p * 3 ^ k := by
          have := mul_le_mul_of_nonneg_left hmax hn0
          linarith
      _ = 2 ^ p * 3 ^ k * (n + 1) := by ring
  have : ((2 ^ (p * j) * 2 ^ k : ℕ) : ℤ) ≤ ((2 ^ p * 3 ^ k * (n + 1) : ℕ) : ℤ) := by
    push_cast
    calc (2 : ℤ) ^ (p * j) * 2 ^ k ≤ |(2 ^ p - 3 ^ k : ℤ) * n - a| * 2 ^ k :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ _ := by exact_mod_cast habs
  exact_mod_cast this

/-- **Sin cuadrados iniciales largos.** Si la palabra de paridad de `n` empieza con un cuadrado `VV` de período `p`
(`T^[p] n ≠ n`), entonces `4^p ≤ 3^p · (n + 1)`: el período es a lo sumo `log(n+1)/log(4/3) ≈ 2,41 · log₂(n+1)`. -/
theorem no_long_square {n p : ℕ} (hsq : ∀ i < p * 2, par n i = par n (i % p)) (hne : T^[p] n ≠ n) :
    4 ^ p ≤ 3 ^ p * (n + 1) := by
  have h := liouville (j := 2) (by norm_num) hsq hne
  set k := (coef (par n) p).1
  have hkp : k ≤ p := coef_fst_le (par n) p
  -- 2^p · 2^k ≤ 3^k (n+1)
  have h1 : 2 ^ p * 2 ^ k ≤ 3 ^ k * (n + 1) := by
    have e : 2 ^ (p * 2) * 2 ^ k = 2 ^ p * (2 ^ p * 2 ^ k) := by ring
    rw [e, mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkp
  rw [hd] at h1 ⊢
  calc 4 ^ (k + d) = 2 ^ (k + d) * 2 ^ k * 2 ^ d := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow, pow_add]; ring
    _ ≤ 3 ^ k * (n + 1) * 2 ^ d := Nat.mul_le_mul_right _ h1
    _ ≤ 3 ^ k * (n + 1) * 3 ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) d)
    _ = 3 ^ (k + d) * (n + 1) := by ring

lemma three_pow_mul_lt (n : ℕ) {p : ℕ} (hp : 4 * (n + 1) ≤ p) : 3 ^ p * (n + 1) < 4 ^ p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h1 : n + 1 < 3 ^ (n + 1) := Nat.lt_pow_self (by norm_num)
  have h2 : 3 ^ 4 * 3 ≤ 4 ^ 4 := by norm_num
  have h3 : 3 ^ (4 * (n + 1)) * 3 ^ (n + 1) ≤ 4 ^ (4 * (n + 1)) := by
    rw [pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left h2 _
  have h4 : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
  calc 3 ^ (4 * (n + 1) + d) * (n + 1) = 3 ^ d * (3 ^ (4 * (n + 1)) * (n + 1)) := by ring
    _ < 3 ^ d * (3 ^ (4 * (n + 1)) * 3 ^ (n + 1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h1 (by positivity)) (by positivity)
    _ ≤ 4 ^ d * 4 ^ (4 * (n + 1)) := Nat.mul_le_mul h4 h3
    _ = 4 ^ (4 * (n + 1) + d) := by ring

/-- **Cuadrados iniciales arbitrariamente largos ⇒ punto periódico.** Si la palabra de paridad de `n` empieza con
cuadrados `VV` de período arbitrariamente grande, `n` está en un ciclo de `T`. Como toda palabra sturmiana empieza con
infinitos cuadrados y no es periódica (Allouche–Davison–Queffélec–Zamboni 2001; Berthé–Holton–Zamboni 2006, §1),
ningún entero tiene palabra de paridad sturmiana (ver `Ideas/liouville2.md`; esa parte no está en Lean). -/
theorem periodic_of_squares {n : ℕ} (h : ∀ N, ∃ p, N ≤ p ∧ ∀ i < p * 2, par n i = par n (i % p)) :
    ∃ p, 0 < p ∧ T^[p] n = n := by
  obtain ⟨p, hp, hsq⟩ := h (4 * (n + 1))
  refine ⟨p, by omega, ?_⟩
  by_contra hne
  have := no_long_square hsq hne
  have := three_pow_mul_lt n hp
  omega

end Collatz.Liouville2
