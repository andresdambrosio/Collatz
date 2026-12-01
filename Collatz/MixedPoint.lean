import Mathlib
import Collatz.Basic

/-!
# El punto mixto: ninguna regla de descenso de radio acotado alcanza (ni siquiera en el grafo no dirigido)

Ronda 11 C, conjetura C1, y la "barrera de Presburger" de `PLAN.md`.

Grafo **no dirigido** de Collatz sobre ℕ: `z` es vecino de `T z` y de sus predecesores (`2z`, y `(z-1)/3` si
`z ≡ 4 (mod 6)`). Teorema (`ball_ge`): si `n ≡ -1 (mod 2^(R+1))` y `n ≡ 0 (mod 3^(R+1))`, todo `z` a distancia
`≤ R` de `n` cumple `z ≥ n`. Corolario (`no_bounded_descent`): para ningún `R` vale
"todo `n ≥ 2` tiene un número menor a distancia `≤ R`". Toda regla finita de descenso (clases de restos + caminos
de largo acotado, o sea, lo expresable en aritmética de Presburger) usa un radio acotado, así que ninguna alcanza.

**Prueba.** Un camino de largo `k` desde `n` es un mapa afín `g` y el nodo vale `g(n)`. Lo seguimos con el
"punto mixto" `(u, b) = (g(-1), g(0))`: `u` es la sombra 2-ádica (decide la paridad) y `b` la 3-ádica (decide
`≡ 1 mod 3`). Como `n` está cerca de `-1` en `ℤ₂` y de `0` en `ℤ₃`, el camino entero y el camino del par toman
las mismas decisiones (`shadow_*`). Invariante (`Ω`): `u ≤ -1` y `b + 1 ≥ (3/2)^e` si el denominador de `b` es
`2^e`. No es cerrado por sí solo; lo cerrado es `J`: "toda la órbita hacia adelante cumple `Ω`" (cerrado hacia
adelante por definición; hacia atrás, `Ω_d` y `Ω_p`, este último usando el paso siguiente). Al final,
`g(n) = (b - u)·n + b ≥ n` porque `b - u ≥ 1` y `b ≥ 0`.

Representación: `u = A / 3^s`, `b = B / 2^t` con `B` impar si `t > 0` (`Red`), todo en enteros.
-/

namespace Mixed

/-- Estado simbólico: `u = A / 3^s` (sombra 2-ádica) y `b = B / 2^t` (sombra 3-ádica). -/
structure St where
  A : ℤ
  s : ℕ
  B : ℤ
  t : ℕ

/-- `b` reducido: `B` impar si `t > 0`. -/
def Red (x : St) : Prop := x.t = 0 ∨ Odd x.B

/-- La mitad de `b = B / 2^t`, en forma reducida. -/
def halfB (B : ℤ) (t : ℕ) : ℤ × ℕ := if t = 0 ∧ Even B then (B / 2, 0) else (B, t + 1)

/-- Paso de Collatz sobre el par (la paridad la decide `u`). -/
def F (x : St) : St :=
  if Even x.A then ⟨x.A / 2, x.s, (halfB x.B x.t).1, (halfB x.B x.t).2⟩
  else ⟨if x.s = 0 then 3 * x.A + 1 else x.A + 3 ^ (x.s - 1), x.s - 1, 3 * x.B + 2 ^ x.t, x.t⟩

/-- Predecesor `y ↦ 2y`. -/
def d (x : St) : St := ⟨2 * x.A, x.s, if x.t = 0 then 2 * x.B else x.B, x.t - 1⟩

/-- Predecesor `y ↦ (y - 1)/3` (válido si `u` es par y `b ≡ 1 mod 3`). -/
def p (x : St) : St := ⟨x.A - 3 ^ x.s, x.s + 1, (x.B - 2 ^ x.t) / 3, x.t⟩

/-- El invariante: `u ≤ -1` y `b + 1 ≥ (3/2)^t`. -/
def Ω (x : St) : Prop := x.A ≤ -3 ^ x.s ∧ (3 : ℤ) ^ x.t ≤ x.B + 2 ^ x.t

/-- Toda la órbita hacia adelante cumple `Ω`. -/
def J (x : St) : Prop := ∀ m, Ω (F^[m] x)

/-! ### Reducción y relaciones entre los pasos -/

lemma red_F {x : St} (h : Red x) : Red (F x) := by
  rcases x with ⟨A, s, B, t⟩
  unfold Red at h ⊢
  simp only at h
  by_cases hA : Even A
  · simp only [F, hA, if_true, halfB]
    by_cases hc : t = 0 ∧ Even B
    · simp [hc]
    · simp only [hc, if_false]; right
      rcases h with h | h
      · subst h; simpa [Int.not_even_iff_odd] using hc
      · exact h
  · simp only [F, hA, if_false]
    rcases Nat.eq_zero_or_pos t with ht | ht
    · left; exact ht
    · right
      have hB : Odd B := h.resolve_left (by omega)
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [pow_succ]
      obtain ⟨k, hk⟩ := hB
      exact ⟨3 * k + 1 + 2 ^ t', by rw [hk]; ring⟩

lemma F_s_le (x : St) : (F x).s ≤ x.s := by
  unfold F; split_ifs <;> simp

lemma F_t_le (x : St) : (F x).t ≤ x.t + 1 := by
  unfold F halfB; split_ifs <;> simp

lemma red_d {x : St} (h : Red x) : Red (d x) := by
  unfold d Red
  rcases Nat.eq_zero_or_pos x.t with ht | ht
  · simp [ht]
  · rcases h with h | h
    · omega
    · right; simp [show x.t ≠ 0 by omega, h]

lemma red_p {x : St} (h : Red x) (h3 : (3 : ℤ) ∣ x.B - 2 ^ x.t) : Red (p x) := by
  unfold p Red
  rcases h with h | h
  · left; exact h
  · rcases Nat.eq_zero_or_pos x.t with ht | ht
    · left; exact ht
    · right
      obtain ⟨q, hq⟩ := h3
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
      obtain ⟨t', ht'⟩ : ∃ t', x.t = t' + 1 := ⟨x.t - 1, by omega⟩
      rw [ht', pow_succ] at hq
      obtain ⟨k, hk⟩ := h
      -- 3q = B - 2^t es impar, así que q es impar
      rcases Int.even_or_odd q with ⟨r, hr⟩ | hodd
      · exfalso; omega
      · exact hodd

lemma F_d {x : St} (h : Red x) : F (d x) = x := by
  rcases x with ⟨A, s, B, t⟩
  have hA : Even (2 * A) := even_two_mul A
  simp only [F, d, hA, if_true]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp [halfB]
  · have hB : Odd B := by rcases h with h | h <;> simp_all
    have : ¬ (t - 1 = 0 ∧ Even B) := fun ⟨_, he⟩ => (Int.not_even_iff_odd.mpr hB) he
    simp [halfB, show t ≠ 0 by omega, this]
    omega

lemma F_p {x : St} (hA : Even x.A) (h3 : (3 : ℤ) ∣ x.B - 2 ^ x.t) : F (p x) = x := by
  rcases x with ⟨A, s, B, t⟩
  simp only at hA h3
  have hodd : ¬ Even (A - 3 ^ s) := by
    rw [Int.even_sub]; simp [hA, Int.not_even_iff_odd, Odd.pow (by decide : Odd (3 : ℤ))]
  simp only [F, p, hodd, if_false, Nat.add_sub_cancel, show s + 1 ≠ 0 by omega]
  obtain ⟨q, hq⟩ := h3
  rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
  congr 1 <;> omega

/-! ### El invariante -/

lemma Ω_d {x : St} (h : Ω x) : Ω (d x) := by
  rcases x with ⟨A, s, B, t⟩
  simp only [Ω, d] at h ⊢
  obtain ⟨hA, hB⟩ := h
  have h3 : (0 : ℤ) < 3 ^ s := by positivity
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp at hB ⊢; omega
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [show t' + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
    rw [pow_succ, pow_succ] at hB
    have : (2 : ℤ) ^ t' ≤ 3 ^ t' := pow_le_pow_left₀ (by norm_num) (by norm_num) t'
    have : (0 : ℤ) < 3 ^ t' := by positivity
    linarith

lemma Ω_p {x : St} (hr : Red x) (h : Ω x) (hF : Ω (F x)) (hA : Even x.A)
    (h3 : (3 : ℤ) ∣ x.B - 2 ^ x.t) : Ω (p x) := by
  rcases x with ⟨A, s, B, t⟩
  simp only at hA h3
  obtain ⟨hA1, hB1⟩ := h
  simp only [F, hA, if_true, Ω] at hF
  obtain ⟨hA2, hB2⟩ := hF
  obtain ⟨q, hq⟩ := h3
  simp only [p, Ω, pow_succ]
  rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
  obtain ⟨a, ha⟩ := hA
  refine ⟨?_, ?_⟩
  · rw [ha] at hA2; rw [show a + a = 2 * a by ring, Int.mul_ediv_cancel_left _ (by norm_num)] at hA2
    omega
  · unfold halfB at hB2
    split_ifs at hB2 with hc
    · obtain ⟨ht, ⟨e, he⟩⟩ := hc
      subst ht
      simp only [pow_zero] at hB2 hq ⊢
      rw [he, show e + e = 2 * e by ring, Int.mul_ediv_cancel_left _ (by norm_num)] at hB2
      omega
    · simp only [pow_succ] at hB2
      linarith

/-! ### `J` es cerrado por los tres movimientos -/

lemma J_F {x : St} (h : J x) : J (F x) := fun m => by
  have := h (m + 1); rwa [Function.iterate_succ_apply] at this

lemma J_pre {x y : St} (hy : Ω y) (hF : F y = x) (h : J x) : J y := by
  intro m
  cases m with
  | zero => exact hy
  | succ m => rw [Function.iterate_succ_apply, hF]; exact h m

lemma J_d {x : St} (hr : Red x) (h : J x) : J (d x) := J_pre (Ω_d (h 0)) (F_d hr) h

lemma J_p {x : St} (hr : Red x) (h : J x) (hA : Even x.A) (h3 : (3 : ℤ) ∣ x.B - 2 ^ x.t) :
    J (p x) := J_pre (Ω_p hr (h 0) (h 1) hA h3) (F_p hA h3) h

/-! ### El punto de partida `(u, b) = (-1, 0)` -/

/-- El estado inicial: `u = -1`, `b = 0`. -/
def x0 : St := ⟨-1, 0, 0, 0⟩

lemma orbit_x0 (m : ℕ) : F^[2 * m] x0 = ⟨-1, 0, 3 ^ m - 2 ^ m, m⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 1 + 1 + 2 * m by ring, Function.iterate_add_apply, ih]
    have hodd : ¬ Even (-1 : ℤ) := by decide
    have hev : Even (-2 : ℤ) := by decide
    have hB : ¬ (m = 0 ∧ Even (3 * (3 ^ m - 2 ^ m) + 2 ^ m : ℤ)) := by
      rintro ⟨rfl, h⟩; revert h; decide
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, F, hodd,
      if_false, if_true, show (3 : ℤ) * -1 + 1 = -2 by norm_num, hev, halfB, hB,
      Nat.zero_sub]
    simp only [show (-2 : ℤ) / 2 = -1 by norm_num, id]
    congr 1; ring

lemma J_x0 : J x0 := by
  intro m
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [orbit_x0]; simp [Ω]
  · rw [show 2 * k + 1 = 1 + 2 * k by ring, Function.iterate_add_apply, orbit_x0]
    simp only [Function.iterate_one, F, show ¬ Even (-1 : ℤ) by decide, if_false, Ω]
    have : (2 : ℤ) ^ k ≤ 3 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have : (0 : ℤ) < 2 ^ k := by positivity
    constructor <;> (try simp); nlinarith

lemma red_x0 : Red x0 := Or.inl rfl

/-! ### Valores racionales -/

/-- `u = A / 3^s`. -/
def uval (x : St) : ℚ := x.A / 3 ^ x.s
/-- `b = B / 2^t`. -/
def bval (x : St) : ℚ := x.B / 2 ^ x.t

lemma val_F_even {x : St} (hA : Even x.A) :
    uval (F x) = uval x / 2 ∧ bval (F x) = bval x / 2 := by
  rcases x with ⟨A, s, B, t⟩
  simp only at hA
  obtain ⟨a, rfl⟩ := hA
  simp only [F, uval, bval, show Even (a + a) from ⟨a, rfl⟩, if_true, halfB]
  rw [show a + a = 2 * a by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
  refine ⟨by push_cast; ring, ?_⟩
  split_ifs with hc
  · obtain ⟨rfl, ⟨e, rfl⟩⟩ := hc
    rw [show e + e = 2 * e by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast; ring
  · simp only; rw [pow_succ]; field_simp

lemma val_F_odd {x : St} (hA : ¬ Even x.A) :
    uval (F x) = 3 * uval x + 1 ∧ bval (F x) = 3 * bval x + 1 := by
  rcases x with ⟨A, s, B, t⟩
  simp only [F, uval, bval, hA, if_false]
  refine ⟨?_, by push_cast; field_simp⟩
  split_ifs with hs
  · subst hs; push_cast; simp
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; rw [pow_succ]; field_simp

lemma val_d (x : St) : uval (d x) = 2 * uval x ∧ bval (d x) = 2 * bval x := by
  rcases x with ⟨A, s, B, t⟩
  simp only [d, uval, bval]
  refine ⟨by push_cast; ring, ?_⟩
  split_ifs with ht
  · subst ht; push_cast; simp
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; rw [pow_succ]; field_simp

lemma val_p {x : St} (h3 : (3 : ℤ) ∣ x.B - 2 ^ x.t) :
    uval (p x) = (uval x - 1) / 3 ∧ bval (p x) = (bval x - 1) / 3 := by
  rcases x with ⟨A, s, B, t⟩
  simp only at h3
  obtain ⟨q, hq⟩ := h3
  simp only [p, uval, bval]
  rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hB : (B : ℚ) = 3 * q + 2 ^ t := by
    have : (B : ℚ) - 2 ^ t = 3 * q := by exact_mod_cast hq
    linarith
  refine ⟨by push_cast; rw [pow_succ]; field_simp, by rw [hB]; field_simp; ring⟩

/-! ### Sombras: el camino entero toma las mismas decisiones que el par -/

/-- El nodo `z` es `g(n)` con `u = g(-1)`, `b = g(0)`. -/
def Rel (n z : ℕ) (x : St) : Prop := (z : ℚ) = (bval x - uval x) * n + bval x

lemma rel_int {n z : ℕ} {x : St} (h : Rel n z x) :
    (2 : ℤ) ^ x.t * 3 ^ x.s * z = (x.B * 3 ^ x.s - x.A * 2 ^ x.t) * n + x.B * 3 ^ x.s := by
  have : ((2 : ℚ) ^ x.t * 3 ^ x.s * z) =
      ((x.B * 3 ^ x.s - x.A * 2 ^ x.t) * n + x.B * 3 ^ x.s : ℤ) := by
    rw [h]; simp only [bval, uval]; push_cast; field_simp
  exact_mod_cast this

lemma shadow_even {K n z : ℕ} {x : St} (h : Rel n z x) (h2 : 2 ^ K ∣ n + 1) (ht : x.t < K) :
    (z % 2 = 0 ↔ Even x.A) := by
  have E := rel_int h
  have key : (2 : ℤ) ^ x.t * (3 ^ x.s * z - x.A) = (x.B * 3 ^ x.s - x.A * 2 ^ x.t) * (n + 1) := by
    linear_combination E
  have hd : (2 : ℤ) ^ (x.t + 1) ∣ 2 ^ x.t * (3 ^ x.s * z - x.A) := by
    rw [key]
    exact Dvd.dvd.mul_left ((pow_dvd_pow 2 (by omega : x.t + 1 ≤ K)).trans
      (by exact_mod_cast h2)) _
  rw [pow_succ] at hd
  have h2' : (2 : ℤ) ∣ 3 ^ x.s * z - x.A :=
    (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ x.t ≠ 0)).mp hd
  have hev : Even ((3 : ℤ) ^ x.s * z - x.A) := even_iff_two_dvd.mpr h2'
  rw [Int.even_sub, Int.even_mul] at hev
  have h3odd : ¬ Even ((3 : ℤ) ^ x.s) := Int.not_even_iff_odd.mpr (Odd.pow (by decide))
  rw [← hev]
  simp only [h3odd, false_or]
  rw [Int.even_coe_nat, Nat.even_iff]

lemma shadow_three {K n z w : ℕ} {x : St} (h : Rel n z x) (h3 : 3 ^ K ∣ n) (hs : x.s < K)
    (hz : z = 3 * w + 1) : (3 : ℤ) ∣ x.B - 2 ^ x.t := by
  have E := rel_int h
  have key : (3 : ℤ) ^ x.s * (2 ^ x.t * z - x.B) = (x.B * 3 ^ x.s - x.A * 2 ^ x.t) * n := by
    linear_combination E
  have hd : (3 : ℤ) ^ (x.s + 1) ∣ 3 ^ x.s * (2 ^ x.t * z - x.B) := by
    rw [key]
    exact Dvd.dvd.mul_left ((pow_dvd_pow 3 (by omega : x.s + 1 ≤ K)).trans
      (by exact_mod_cast h3)) _
  rw [pow_succ] at hd
  obtain ⟨r, hr⟩ := (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ x.s ≠ 0)).mp hd
  exact ⟨2 ^ x.t * w - r, by rw [hz] at hr; push_cast at hr; linear_combination -hr⟩

/-! ### El grafo no dirigido y el teorema -/

/-- `Ball n k z`: hay un camino de largo `k` de `n` a `z` en el grafo no dirigido de `T`. -/
inductive Ball (n : ℕ) : ℕ → ℕ → Prop
  | refl : Ball n 0 n
  | step {k z w : ℕ} : Ball n k z → (w = T z ∨ z = T w) → Ball n (k + 1) w

lemma ball_inv {R n : ℕ} (h2 : 2 ^ (R + 1) ∣ n + 1) (h3 : 3 ^ (R + 1) ∣ n) {k z : ℕ}
    (hz : Ball n k z) (hk : k ≤ R) :
    ∃ x, Rel n z x ∧ J x ∧ Red x ∧ x.s ≤ k ∧ x.t ≤ k := by
  induction hz with
  | refl => exact ⟨x0, by simp [Rel, bval, uval, x0], J_x0, red_x0, le_refl _, le_refl _⟩
  | @step k z w _ hadj ih =>
    obtain ⟨x, hR, hJ, hr, hs, ht⟩ := ih (by omega)
    have hev := shadow_even hR h2 (by omega)
    rcases hadj with hw | hw
    · -- hacia adelante
      refine ⟨F x, ?_, J_F hJ, red_F hr, ?_, ?_⟩
      · by_cases hz2 : z % 2 = 0
        · obtain ⟨hu, hb⟩ := val_F_even (hev.mp hz2)
          have : (w : ℚ) = z / 2 := by
            rw [hw]; simp only [T, hz2, if_true]
            rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero hz2) (by norm_num)]; norm_num
          unfold Rel; rw [hu, hb, this, hR]; ring
        · have hA : ¬ Even x.A := fun h => hz2 (hev.mpr h)
          obtain ⟨hu, hb⟩ := val_F_odd hA
          have : (w : ℚ) = 3 * z + 1 := by rw [hw]; simp only [T, hz2, if_false]; push_cast; ring
          unfold Rel; rw [hu, hb, this, hR]; ring
      · have := F_s_le x; omega
      · have := F_t_le x; omega
    · -- hacia atrás
      by_cases hw2 : w % 2 = 0
      · have hwz : w = 2 * z := by rw [hw]; simp only [T, hw2, if_true]; omega
        obtain ⟨hu, hb⟩ := val_d x
        refine ⟨d x, ?_, J_d hr hJ, red_d hr, by simp [d]; omega, by simp [d]; omega⟩
        unfold Rel; rw [hu, hb, hwz]; push_cast; rw [hR]; ring
      · have hz3 : z = 3 * w + 1 := by rw [hw]; simp [T, hw2]
        have hA : Even x.A := hev.mp (by omega)
        have h3' := shadow_three hR h3 (by omega) hz3
        obtain ⟨hu, hb⟩ := val_p h3'
        refine ⟨p x, ?_, J_p hr hJ hA h3', red_p hr h3', by simp [p]; omega,
          by simp [p]; omega⟩
        have : (w : ℚ) = (z - 1) / 3 := by rw [hz3]; push_cast; ring
        unfold Rel; rw [hu, hb, this, hR]; ring

/-- **El punto mixto.** Si `n ≡ -1 (mod 2^(R+1))` y `n ≡ 0 (mod 3^(R+1))`, ningún número a distancia `≤ R`
de `n` en el grafo no dirigido de Collatz es menor que `n`. -/
theorem ball_ge {R n : ℕ} (h2 : 2 ^ (R + 1) ∣ n + 1) (h3 : 3 ^ (R + 1) ∣ n) {k z : ℕ}
    (hz : Ball n k z) (hk : k ≤ R) : n ≤ z := by
  obtain ⟨x, hR, hJ, -, -, -⟩ := ball_inv h2 h3 hz hk
  obtain ⟨hA, hB⟩ := hJ 0
  simp only [Function.iterate_zero, id] at hA hB
  have hu : uval x ≤ -1 := by
    unfold uval
    rw [div_le_iff₀ (by positivity)]
    have : (x.A : ℚ) ≤ -3 ^ x.s := by exact_mod_cast hA
    linarith
  have hb : 0 ≤ bval x := by
    unfold bval
    apply div_nonneg _ (by positivity)
    have : (2 : ℤ) ^ x.t ≤ 3 ^ x.t := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have : (0 : ℤ) ≤ x.B := by linarith
    exact_mod_cast this
  have : (n : ℚ) ≤ z := by
    rw [hR]
    have hn : (0 : ℚ) ≤ n := by positivity
    nlinarith
  exact_mod_cast this

/-- Hay infinitos `n` con esa forma. -/
theorem exists_mixed (R N : ℕ) : ∃ n, N ≤ n ∧ 2 ^ (R + 1) ∣ n + 1 ∧ 3 ^ (R + 1) ∣ n := by
  have co : Nat.Coprime (2 ^ (R + 1)) (3 ^ (R + 1)) := Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder co (2 ^ (R + 1) - 1) 0
  have hpos : 1 ≤ 2 ^ (R + 1) := Nat.one_le_two_pow
  refine ⟨k + N * (2 ^ (R + 1) * 3 ^ (R + 1)), ?_, ?_, ?_⟩
  · have : 1 ≤ 2 ^ (R + 1) * 3 ^ (R + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  · have : k + 1 ≡ 2 ^ (R + 1) - 1 + 1 [MOD 2 ^ (R + 1)] := hk1.add_right 1
    rw [Nat.sub_add_cancel hpos] at this
    have hd : 2 ^ (R + 1) ∣ k + 1 := (Nat.modEq_zero_iff_dvd).mp (this.trans (by simp [Nat.ModEq]))
    rw [show k + N * (2 ^ (R + 1) * 3 ^ (R + 1)) + 1 = (k + 1) + 2 ^ (R + 1) * (N * 3 ^ (R + 1)) by ring]
    exact dvd_add hd (dvd_mul_right _ _)
  · have hd : 3 ^ (R + 1) ∣ k := (Nat.modEq_zero_iff_dvd).mp hk2
    rw [show N * (2 ^ (R + 1) * 3 ^ (R + 1)) = 3 ^ (R + 1) * (N * 2 ^ (R + 1)) by ring]
    exact dvd_add hd (dvd_mul_right _ _)

/-- **Barrera.** Para ningún radio `R` vale "todo `n ≥ 2` tiene, a distancia `≤ R` en el grafo no dirigido de
Collatz, un número menor". Toda prueba por descenso con una regla finita (clases de restos y caminos de largo
acotado, hacia adelante o hacia atrás) daría un tal `R`. -/
theorem no_bounded_descent (R : ℕ) :
    ¬ ∀ n, 2 ≤ n → ∃ k z, k ≤ R ∧ Ball n k z ∧ z < n := by
  intro H
  obtain ⟨n, hn, h2, h3⟩ := exists_mixed R 2
  obtain ⟨k, z, hk, hz, hlt⟩ := H n hn
  exact absurd (ball_ge h2 h3 hz hk) (by omega)

end Mixed
