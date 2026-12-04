import Collatz.Forge.Basic

/-!
# Teorema de Terras (1976) / Everett (1977): casi todo `n` desciende

Mapa acelerado `Collatz.T`. Decimos que `n` **desciende** si alguna iterada es menor: `∃ i, T^[i] n < n`.

**Teorema** (`tendsto_nonDesc`): la proporción de `n < N` que no descienden tiende a `0`.

## La prueba (elemental, sin la biyección de Terras)

1. `shift`: durante los primeros `k` pasos, `n` y `n + 2^k m` siguen la misma paridad y
   `T^[i] (n + 2^k m) = T^[i] n + 3^{j_i} 2^{k-i} m`, con `j_i` la cantidad de impares (`oc`).
2. `W_eq`: `∑_{r < 2^k} a^{j_k(r)} b^{k - j_k(r)} = (a+b)^k`. Al pasar de `2^k` a `2^{k+1}`, `r` y `r + 2^k` coinciden
   en `k` pasos y difieren en la paridad del paso `k` (porque `3^j` es impar).
3. `card_bad_mul_le` (Chernoff con `3^5 < 2^8`): los `r < 2^k` con `2^k ≤ 3^{j_k(r)}` son a lo sumo
   `(314358881/161051000)^k = (2ρ)^k`, con `ρ = 314358881/322102000 < 1`.
4. `small_or_bad`: si `r = n mod 2^k` cumple `3^{j_k(r)} < 2^k`, entonces `T^[k] n < n` salvo para `n < 2^k (M_k + 1)`.
5. Conteo y límite.
-/

namespace TerrasDensity

open Collatz Finset Filter Topology

/-- Cantidad de pasos impares entre los primeros `k` de la órbita de `n`. -/
def oc (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oc n k + T^[k] n % 2

lemma oc_le (n : ℕ) : ∀ k, oc n k ≤ k
  | 0 => le_rfl
  | k + 1 => by
    have := oc_le n k
    have : T^[k] n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    simp only [oc]; omega

lemma T_add_two_mul (y t : ℕ) :
    T (y + 2 * t) = T y + (if y % 2 = 0 then t else 3 * t) ∧ (y + 2 * t) % 2 = y % 2 := by
  refine ⟨?_, by omega⟩
  unfold T
  by_cases h : y % 2 = 0
  · have h' : (y + 2 * t) % 2 = 0 := by omega
    rw [if_pos h', if_pos h, if_pos h]; omega
  · have h' : ¬ (y + 2 * t) % 2 = 0 := by omega
    rw [if_neg h', if_neg h, if_neg h]; omega

/-- **Desfase.** Durante `i ≤ k` pasos, `n + 2^k m` sigue a `n` con la misma paridad. -/
theorem shift (n k m : ℕ) : ∀ i, i ≤ k →
    T^[i] (n + 2 ^ k * m) = T^[i] n + 3 ^ (oc n i) * 2 ^ (k - i) * m ∧ oc (n + 2 ^ k * m) i = oc n i
  | 0, _ => by simp [oc]
  | i + 1, hi => by
    obtain ⟨h1, h2⟩ := shift n k m i (by omega)
    have hd : 2 ^ (k - i) = 2 * 2 ^ (k - (i + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hY : T^[i] (n + 2 ^ k * m) = T^[i] n + 2 * (3 ^ (oc n i) * 2 ^ (k - (i + 1)) * m) := by
      rw [h1, hd]; ring
    obtain ⟨hT, hpar⟩ := T_add_two_mul (T^[i] n) (3 ^ (oc n i) * 2 ^ (k - (i + 1)) * m)
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply', hY, hT, Function.iterate_succ_apply']
      simp only [oc]
      rcases Nat.mod_two_eq_zero_or_one (T^[i] n) with h | h
      · simp [h]
      · simp [h, pow_succ]; ring
    · simp only [oc]; rw [h2, hY, hpar]

lemma three_pow_odd (e : ℕ) : 3 ^ e % 2 = 1 :=
  Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))

/-- `r` y `r + 2^k` coinciden en `k` pasos y difieren en la paridad del paso `k`. -/
theorem oc_flip (r k : ℕ) : oc (r + 2 ^ k) (k + 1) + oc r (k + 1) = 2 * oc r k + 1 := by
  have h := shift r k 1 k le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at h
  simp only [oc, h.1, h.2]
  have := three_pow_odd (oc r k)
  have : T^[k] r % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

/-- Suma con pesos sobre los residuos mod `2^k`. -/
def W (a b k : ℕ) : ℕ := ∑ r ∈ range (2 ^ k), a ^ (oc r k) * b ^ (k - oc r k)

theorem W_succ (a b k : ℕ) : W a b (k + 1) = (a + b) * W a b k := by
  unfold W
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have h0 := oc_le r k
  have hs := oc_flip r k
  rw [show 2 ^ k + r = r + 2 ^ k from add_comm _ _]
  have hp : oc r (k + 1) = oc r k + T^[k] r % 2 := rfl
  rcases Nat.mod_two_eq_zero_or_one (T^[k] r) with hp0 | hp0
  · have e1 : oc r (k + 1) = oc r k := by omega
    have e2 : oc (r + 2 ^ k) (k + 1) = oc r k + 1 := by omega
    rw [e1, e2, show k + 1 - oc r k = (k - oc r k) + 1 by omega,
      show k + 1 - (oc r k + 1) = k - oc r k by omega]
    ring
  · have e1 : oc r (k + 1) = oc r k + 1 := by omega
    have e2 : oc (r + 2 ^ k) (k + 1) = oc r k := by omega
    rw [e1, e2, show k + 1 - oc r k = (k - oc r k) + 1 by omega,
      show k + 1 - (oc r k + 1) = k - oc r k by omega]
    ring

theorem W_eq (a b : ℕ) : ∀ k, W a b k = (a + b) ^ k
  | 0 => by simp [W, oc]
  | k + 1 => by rw [W_succ, W_eq a b k, pow_succ, mul_comm]

/-- Residuos "malos": los que no bajan en `k` pasos por el factor multiplicativo. -/
def Bad (k : ℕ) : Finset ℕ := (range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oc r k))

lemma five_le_of_bad {c k : ℕ} (h : 2 ^ k ≤ 3 ^ c) : 5 * k ≤ 8 * c := by
  by_contra hlt
  push Not at hlt
  have hk : k ≠ 0 := by omega
  have h8 := Nat.pow_le_pow_left h 8
  rw [← pow_mul, ← pow_mul] at h8
  have h1 : 3 ^ (c * 8) ≤ 3 ^ (5 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 3 ^ (5 * k) < 2 ^ (k * 8) := by
    rw [pow_mul, mul_comm k 8, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) hk
  omega

lemma weight_le {c k : ℕ} (hc : c ≤ k) (h : 5 * k ≤ 8 * c) :
    11 ^ (5 * k) * 10 ^ (3 * k) ≤ (11 ^ 8) ^ c * (10 ^ 8) ^ (k - c) := by
  have e1 : (11 ^ 8) ^ c = 11 ^ (5 * k) * 11 ^ (8 * c - 5 * k) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have e2 : (10 ^ 8) ^ (k - c) = 10 ^ (8 * (k - c)) := by rw [← pow_mul]
  have e3 : 10 ^ (3 * k) = 10 ^ (8 * c - 5 * k) * 10 ^ (8 * (k - c)) := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2, e3]
  have : 10 ^ (8 * c - 5 * k) ≤ 11 ^ (8 * c - 5 * k) := Nat.pow_le_pow_left (by norm_num) _
  calc 11 ^ (5 * k) * (10 ^ (8 * c - 5 * k) * 10 ^ (8 * (k - c)))
      ≤ 11 ^ (5 * k) * (11 ^ (8 * c - 5 * k) * 10 ^ (8 * (k - c))) := by gcongr
    _ = _ := by ring

/-- **Cota de Chernoff** para los residuos malos. -/
theorem card_bad_mul_le (k : ℕ) :
    (Bad k).card * (11 ^ (5 * k) * 10 ^ (3 * k)) ≤ (11 ^ 8 + 10 ^ 8) ^ k := by
  rw [← W_eq]
  unfold W Bad
  calc _ = ∑ r ∈ (range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oc r k)), 11 ^ (5 * k) * 10 ^ (3 * k) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ r ∈ (range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oc r k)),
          (11 ^ 8) ^ (oc r k) * (10 ^ 8) ^ (k - oc r k) :=
        sum_le_sum (fun r hr => weight_le (oc_le r k) (five_le_of_bad (mem_filter.mp hr).2))
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- `n` desciende si alguna iterada es menor que `n`. -/
def Desc (n : ℕ) : Prop := ∃ i, T^[i] n < n

/-- Cota para las excepciones de los residuos buenos. -/
def M (k : ℕ) : ℕ := ∑ r ∈ range (2 ^ k), T^[k] r

lemma le_M {r k : ℕ} (hr : r < 2 ^ k) : T^[k] r ≤ M k :=
  single_le_sum (f := fun r => T^[k] r) (fun _ _ => Nat.zero_le _) (mem_range.mpr hr)

theorem small_or_bad (k n : ℕ) (hn : ¬ Desc n) : n < 2 ^ k * (M k + 1) ∨ n % 2 ^ k ∈ Bad k := by
  obtain ⟨r, m, hr, rfl⟩ : ∃ r m, r < 2 ^ k ∧ n = r + 2 ^ k * m :=
    ⟨n % 2 ^ k, n / 2 ^ k, Nat.mod_lt _ (by positivity), (Nat.mod_add_div _ _).symm⟩
  have hmod : (r + 2 ^ k * m) % 2 ^ k = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hmod]
  by_cases hb : 2 ^ k ≤ 3 ^ (oc r k)
  · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr hr, hb⟩)
  · left
    push Not at hb
    have hs := (shift r k m k le_rfl).1
    simp only [Nat.sub_self, pow_zero, mul_one] at hs
    have hnd : ¬ T^[k] (r + 2 ^ k * m) < r + 2 ^ k * m := fun h => hn ⟨k, h⟩
    rw [hs] at hnd
    have h3 : (3 ^ (oc r k) + 1) * m ≤ 2 ^ k * m := Nat.mul_le_mul_right _ hb
    have hM := le_M hr
    have hmM : m ≤ M k := by nlinarith
    nlinarith

open Classical in
/-- Cantidad de `n < N` que no descienden. -/
noncomputable def nonDesc (N : ℕ) : ℕ := ((range N).filter (fun n => ¬ Desc n)).card

lemma card_filter_mod_le (q N : ℕ) (_hq : 0 < q) (S : Finset ℕ) :
    ((range N).filter (fun n => n % q ∈ S)).card ≤ S.card * (N / q + 1) := by
  rw [← card_range (N / q + 1), ← card_product]
  apply card_le_card_of_injOn (fun n => (n % q, n / q))
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
    simp only [coe_product, coe_range, Set.mem_prod, mem_coe, Set.mem_Iio]
    exact ⟨hn.2, Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.le)⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    rw [← Nat.mod_add_div a q, ← Nat.mod_add_div b q, h.1, h.2]

theorem nonDesc_le (k N : ℕ) :
    nonDesc N ≤ 2 ^ k * (M k + 1) + (Bad k).card * (N / 2 ^ k + 1) := by
  classical
  unfold nonDesc
  calc _ ≤ (range (2 ^ k * (M k + 1)) ∪ (range N).filter (fun n => n % 2 ^ k ∈ Bad k)).card := by
        apply card_le_card
        intro n hn
        rw [mem_filter] at hn
        rcases small_or_bad k n hn.2 with h | h
        · exact mem_union_left _ (mem_range.mpr h)
        · exact mem_union_right _ (mem_filter.mpr ⟨hn.1, h⟩)
    _ ≤ _ := (card_union_le _ _).trans
        (by rw [card_range]; exact Nat.add_le_add_left (card_filter_mod_le _ _ (by positivity) _) _)

/-- `|Bad k| ≤ (2ρ)^k` en los reales, con `2ρ = 314358881/161051000`. -/
lemma card_bad_le_real (k : ℕ) :
    ((Bad k).card : ℝ) ≤ ((314358881 : ℝ) / 161051000) ^ k := by
  have h := card_bad_mul_le k
  have e1 : 11 ^ (5 * k) * 10 ^ (3 * k) = 161051000 ^ k := by
    rw [pow_mul, pow_mul, ← mul_pow]; norm_num
  have e2 : (11 ^ 8 + 10 ^ 8 : ℕ) = 314358881 := by norm_num
  rw [e1, e2] at h
  have h' : ((Bad k).card : ℝ) * (161051000 : ℝ) ^ k ≤ (314358881 : ℝ) ^ k := by exact_mod_cast h
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact h'

/-- **Teorema de Terras.** La proporción de `n < N` que no descienden tiende a `0`. -/
theorem tendsto_nonDesc : Tendsto (fun N : ℕ => (nonDesc N : ℝ) / N) atTop (𝓝 0) := by
  set ρ : ℝ := 314358881 / 322102000
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by norm_num [ρ]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) hρ1
  set C : ℝ := (2 ^ k * (M k + 1) : ℕ) + ((314358881 : ℝ) / 161051000) ^ k
  have hC : 0 ≤ C := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNgt : 2 * C / ε < N := lt_of_lt_of_le hN0 (by exact_mod_cast (show N0 ≤ N by omega))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hb := card_bad_le_real k
  have hle : (nonDesc N : ℝ) ≤ (2 ^ k * (M k + 1) : ℕ) + ((Bad k).card : ℝ) * ((N / 2 ^ k : ℕ) + 1) := by
    exact_mod_cast nonDesc_le k N
  have hdiv : ((N / 2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) / 2 ^ k := by
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ k); simpa using this
  have h2ρ : ((314358881 : ℝ) / 161051000) ^ k = ρ ^ k * 2 ^ k := by
    rw [← mul_pow]; norm_num [ρ]
  have key : (nonDesc N : ℝ) ≤ C + ρ ^ k * N := by
    calc (nonDesc N : ℝ) ≤ (2 ^ k * (M k + 1) : ℕ) + ((Bad k).card : ℝ) * ((N / 2 ^ k : ℕ) + 1) := hle
      _ ≤ (2 ^ k * (M k + 1) : ℕ) + ((314358881 : ℝ) / 161051000) ^ k * ((N : ℝ) / 2 ^ k + 1) := by
          gcongr
      _ = C + ρ ^ k * N := by
          rw [h2ρ]; simp only [C, h2ρ]; field_simp; ring
  rw [div_lt_iff₀ hNpos]
  have : 2 * C < ε * N := by rw [div_lt_iff₀ hε] at hNgt; linarith [mul_comm (N : ℝ) ε]
  nlinarith


/-! ## Versión cuantitativa: ahorro de potencia -/

lemma T_le_two_mul (y : ℕ) : T y ≤ 2 * y := by
  unfold T; split_ifs <;> omega

lemma iterate_le (k y : ℕ) : T^[k] y ≤ 2 ^ k * y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    calc T^[k] (T y) ≤ 2 ^ k * T y := ih _
      _ ≤ 2 ^ k * (2 * y) := Nat.mul_le_mul_left _ (T_le_two_mul y)
      _ = 2 ^ (k + 1) * y := by ring

lemma M_le (k : ℕ) : M k ≤ 8 ^ k := by
  unfold M
  calc ∑ r ∈ range (2 ^ k), T^[k] r ≤ ∑ _r ∈ range (2 ^ k), 4 ^ k := by
        apply sum_le_sum
        intro r hr
        have hr' := mem_range.mp hr
        calc T^[k] r ≤ 2 ^ k * r := iterate_le k r
          _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ hr'.le
          _ = 4 ^ k := by rw [← mul_pow]; norm_num
    _ = 8 ^ k := by rw [sum_const, card_range, smul_eq_mul, ← mul_pow]; norm_num

/-- **Terras cuantitativo.** Entre los `n < 256^k`, a lo sumo `4 · 250^k` no descienden: `O(N^{0,9957})`. -/
theorem nonDesc_pow_le (k : ℕ) : nonDesc (256 ^ k) ≤ 4 * 250 ^ k := by
  have h := nonDesc_le k (256 ^ k)
  have hdiv : 256 ^ k / 2 ^ k = 128 ^ k := by
    rw [show (256 : ℕ) = 128 * 2 by norm_num, mul_pow, Nat.mul_div_cancel _ (by positivity)]
  rw [hdiv] at h
  have hM := M_le k
  have hB := card_bad_mul_le k
  have e1 : 11 ^ (5 * k) * 10 ^ (3 * k) = 161051000 ^ k := by
    rw [pow_mul, pow_mul, ← mul_pow]; norm_num
  have e2 : (11 ^ 8 + 10 ^ 8 : ℕ) = 314358881 := by norm_num
  rw [e1, e2] at hB
  -- |Bad| · (128^k + 1) ≤ 2 · 250^k
  have hB2 : (Bad k).card * (128 ^ k + 1) ≤ 2 * 250 ^ k := by
    have h1 : 128 ^ k + 1 ≤ 2 * 128 ^ k := by have := Nat.one_le_pow k 128 (by norm_num); omega
    have h2 : 314358881 ^ k * 128 ^ k ≤ 250 ^ k * 161051000 ^ k := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) k
    have hpos : 0 < 161051000 ^ k := by positivity
    have : (Bad k).card * (128 ^ k + 1) * 161051000 ^ k ≤ 2 * 250 ^ k * 161051000 ^ k := by
      calc (Bad k).card * (128 ^ k + 1) * 161051000 ^ k
          = (Bad k).card * 161051000 ^ k * (128 ^ k + 1) := by ring
        _ ≤ 314358881 ^ k * (2 * 128 ^ k) := Nat.mul_le_mul hB h1
        _ = 2 * (314358881 ^ k * 128 ^ k) := by ring
        _ ≤ 2 * (250 ^ k * 161051000 ^ k) := Nat.mul_le_mul_left _ h2
        _ = 2 * 250 ^ k * 161051000 ^ k := by ring
    exact Nat.le_of_mul_le_mul_right this hpos
  have h16 : 2 ^ k * (8 ^ k + 1) ≤ 2 * 250 ^ k := by
    have a1 : 2 ^ k * 8 ^ k = 16 ^ k := by rw [← mul_pow]; norm_num
    have a2 : 16 ^ k ≤ 250 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have a3 : 2 ^ k ≤ 250 ^ k := Nat.pow_le_pow_left (by norm_num) k
    calc 2 ^ k * (8 ^ k + 1) = 2 ^ k * 8 ^ k + 2 ^ k := by ring
      _ ≤ 2 * 250 ^ k := by omega
  calc nonDesc (256 ^ k) ≤ 2 ^ k * (M k + 1) + (Bad k).card * (128 ^ k + 1) := h
    _ ≤ 2 ^ k * (8 ^ k + 1) + (Bad k).card * (128 ^ k + 1) := by gcongr
    _ ≤ 4 * 250 ^ k := by omega


/-! ## Tipo Korec/Allouche: casi todo `n < 512^m` cae a `≤ 2·243^m ≈ n^{0,8805}` -/

/-- **Invariante.** `2^k T^k(n) ≤ 3^j (n + 2^k)`, con `j` la cantidad de impares. -/
theorem two_pow_mul_iterate_le (n : ℕ) : ∀ k, 2 ^ k * T^[k] n ≤ 3 ^ (oc n k) * (n + 2 ^ k)
  | 0 => by simp [oc]
  | k + 1 => by
    have ih := two_pow_mul_iterate_le n k
    rw [Function.iterate_succ_apply']
    simp only [oc]
    set y := T^[k] n
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · rw [T_of_even h, h, add_zero]
      have : 2 ^ (k + 1) * (y / 2) ≤ 2 ^ k * y := by
        rw [pow_succ]; have := Nat.mul_div_le y 2; nlinarith [Nat.zero_le (2 ^ k)]
      have h2 : 3 ^ oc n k * (n + 2 ^ k) ≤ 3 ^ oc n k * (n + 2 ^ (k + 1)) :=
        Nat.mul_le_mul_left _ (by rw [pow_succ]; omega)
      omega
    · rw [T_of_odd h, h]
      have e : 2 ^ (k + 1) * ((3 * y + 1) / 2) = 2 ^ k * (3 * y + 1) := by
        rw [pow_succ, mul_assoc, Nat.mul_div_cancel' (by omega)]
      rw [e]
      have h3 : 1 ≤ 3 ^ oc n k := Nat.one_le_pow _ _ (by norm_num)
      calc 2 ^ k * (3 * y + 1) = 3 * (2 ^ k * y) + 2 ^ k := by ring
        _ ≤ 3 * (3 ^ oc n k * (n + 2 ^ k)) + 3 * 3 ^ oc n k * 2 ^ k := by
            exact Nat.add_le_add (Nat.mul_le_mul_left 3 ih) (Nat.le_mul_of_pos_left _ (by positivity))
        _ = 3 ^ (oc n k + 1) * (n + 2 ^ (k + 1)) := by ring

lemma weight_le_korec {c m : ℕ} (hc : c ≤ 9 * m) (h : 5 * m ≤ c) :
    800000 ^ m ≤ 5 ^ c * 4 ^ (9 * m - c) := by
  have e0 : (800000 : ℕ) ^ m = 5 ^ (5 * m) * 4 ^ (4 * m) := by
    rw [pow_mul, pow_mul, ← mul_pow]; norm_num
  have e1 : 5 ^ c = 5 ^ (5 * m) * 5 ^ (c - 5 * m) := by rw [← pow_add]; congr 1; omega
  have e3 : 4 ^ (4 * m) = 4 ^ (c - 5 * m) * 4 ^ (9 * m - c) := by rw [← pow_add]; congr 1; omega
  rw [e0, e1, e3]
  have : 4 ^ (c - 5 * m) ≤ 5 ^ (c - 5 * m) := Nat.pow_le_pow_left (by norm_num) _
  calc 5 ^ (5 * m) * (4 ^ (c - 5 * m) * 4 ^ (9 * m - c))
      ≤ 5 ^ (5 * m) * (5 ^ (c - 5 * m) * 4 ^ (9 * m - c)) := by gcongr
    _ = _ := by ring

/-- **Tipo Korec/Allouche.** Entre los `n < 512^m`, los que no llegan a un valor `≤ 2·243^m` en `9m` pasos son a lo
sumo `(387420489/800000)^m ≈ 484,3^m`: una fracción `≤ 0,946^m`. Como `243 = 512^{0,8805…}`, casi todo `n` cae por
debajo de `≈ n^{0,8805}`. -/
theorem korec_count (m : ℕ) :
    ((range (512 ^ m)).filter (fun n => 2 * 243 ^ m < T^[9 * m] n)).card * 800000 ^ m ≤ 387420489 ^ m := by
  have h512 : (512 : ℕ) ^ m = 2 ^ (9 * m) := by rw [pow_mul]; norm_num
  have h9 : (387420489 : ℕ) ^ m = (5 + 4) ^ (9 * m) := by rw [pow_mul]; norm_num
  rw [h9, ← W_eq]
  unfold W
  have hsub : (range (512 ^ m)).filter (fun n => 2 * 243 ^ m < T^[9 * m] n) ⊆
      (range (2 ^ (9 * m))).filter (fun r => 5 * m ≤ oc r (9 * m)) := by
    intro n hn
    rw [mem_filter, mem_range, h512] at hn
    refine mem_filter.mpr ⟨mem_range.mpr hn.1, ?_⟩
    by_contra hlt
    push Not at hlt
    have hinv := two_pow_mul_iterate_le n (9 * m)
    have hj : 3 ^ oc n (9 * m) ≤ 243 ^ m := by
      rw [show (243 : ℕ) = 3 ^ 5 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt2 : n + 2 ^ (9 * m) < 2 * 2 ^ (9 * m) := by omega
    have : 2 ^ (9 * m) * T^[9 * m] n < 2 ^ (9 * m) * (2 * 243 ^ m) := by
      calc 2 ^ (9 * m) * T^[9 * m] n ≤ 3 ^ oc n (9 * m) * (n + 2 ^ (9 * m)) := hinv
        _ ≤ 243 ^ m * (n + 2 ^ (9 * m)) := Nat.mul_le_mul_right _ hj
        _ < 243 ^ m * (2 * 2 ^ (9 * m)) := Nat.mul_lt_mul_of_pos_left hlt2 (by positivity)
        _ = 2 ^ (9 * m) * (2 * 243 ^ m) := by ring
    have := lt_of_mul_lt_mul_left this
    omega
  calc _ ≤ ((range (2 ^ (9 * m))).filter (fun r => 5 * m ≤ oc r (9 * m))).card * 800000 ^ m :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ = ∑ r ∈ (range (2 ^ (9 * m))).filter (fun r => 5 * m ≤ oc r (9 * m)), 800000 ^ m := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ r ∈ (range (2 ^ (9 * m))).filter (fun r => 5 * m ≤ oc r (9 * m)),
          5 ^ (oc r (9 * m)) * 4 ^ (9 * m - oc r (9 * m)) :=
        sum_le_sum (fun r hr => weight_le_korec (oc_le r _) (mem_filter.mp hr).2)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)


/-! ## Versión paramétrica: exponentes cerca de Korec -/

lemma weight_le_gen {u v p q m c : ℕ} (huv : v ≤ u) (hc : c ≤ q * m) (h : p * m ≤ c) (hpq : p ≤ q) :
    (u ^ p * v ^ (q - p)) ^ m ≤ u ^ c * v ^ (q * m - c) := by
  have e0 : (u ^ p * v ^ (q - p)) ^ m = u ^ (p * m) * v ^ ((q - p) * m) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e1 : u ^ c = u ^ (p * m) * u ^ (c - p * m) := by rw [← pow_add]; congr 1; omega
  have hqm : (q - p) * m = (c - p * m) + (q * m - c) := by
    rw [Nat.sub_mul]; have : p * m ≤ q * m := Nat.mul_le_mul_right _ hpq; omega
  have e3 : v ^ ((q - p) * m) = v ^ (c - p * m) * v ^ (q * m - c) := by rw [hqm, pow_add]
  rw [e0, e1, e3]
  have : v ^ (c - p * m) ≤ u ^ (c - p * m) := Nat.pow_le_pow_left huv _
  calc u ^ (p * m) * (v ^ (c - p * m) * v ^ (q * m - c))
      ≤ u ^ (p * m) * (u ^ (c - p * m) * v ^ (q * m - c)) := by gcongr
    _ = _ := by ring

/-- **Korec paramétrico.** Entre los `n < 2^{qm}`, los que no llegan a `≤ 2·3^{pm}` en `qm` pasos, multiplicados por
`(u^p v^{q−p})^m`, son a lo sumo `((u+v)^q)^m`. Si `(u+v)^q < 2^q u^p v^{q−p}` la fracción tiende a 0 y el valor
alcanzado es `≈ n^{(p/q) log₂ 3}`. -/
theorem korec_count_gen (p q u v m : ℕ) (hpq : p ≤ q) (huv : v ≤ u) :
    ((range (2 ^ (q * m))).filter (fun n => 2 * 3 ^ (p * m) < T^[q * m] n)).card * (u ^ p * v ^ (q - p)) ^ m
      ≤ ((u + v) ^ q) ^ m := by
  rw [← pow_mul, ← W_eq]
  unfold W
  have hsub : (range (2 ^ (q * m))).filter (fun n => 2 * 3 ^ (p * m) < T^[q * m] n) ⊆
      (range (2 ^ (q * m))).filter (fun r => p * m ≤ oc r (q * m)) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    refine mem_filter.mpr ⟨mem_range.mpr hn.1, ?_⟩
    by_contra hlt
    push Not at hlt
    have hinv := two_pow_mul_iterate_le n (q * m)
    have hj : 3 ^ oc n (q * m) ≤ 3 ^ (p * m) := Nat.pow_le_pow_right (by norm_num) hlt.le
    have hlt2 : n + 2 ^ (q * m) < 2 * 2 ^ (q * m) := by omega
    have : 2 ^ (q * m) * T^[q * m] n < 2 ^ (q * m) * (2 * 3 ^ (p * m)) := by
      calc 2 ^ (q * m) * T^[q * m] n ≤ 3 ^ oc n (q * m) * (n + 2 ^ (q * m)) := hinv
        _ ≤ 3 ^ (p * m) * (n + 2 ^ (q * m)) := Nat.mul_le_mul_right _ hj
        _ < 3 ^ (p * m) * (2 * 2 ^ (q * m)) := Nat.mul_lt_mul_of_pos_left hlt2 (by positivity)
        _ = 2 ^ (q * m) * (2 * 3 ^ (p * m)) := by ring
    have := lt_of_mul_lt_mul_left this
    omega
  calc _ ≤ ((range (2 ^ (q * m))).filter (fun r => p * m ≤ oc r (q * m))).card * (u ^ p * v ^ (q - p)) ^ m :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ = ∑ r ∈ (range (2 ^ (q * m))).filter (fun r => p * m ≤ oc r (q * m)), (u ^ p * v ^ (q - p)) ^ m := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ r ∈ (range (2 ^ (q * m))).filter (fun r => p * m ≤ oc r (q * m)),
          u ^ (oc r (q * m)) * v ^ (q * m - oc r (q * m)) :=
        sum_le_sum (fun r hr => weight_le_gen huv (oc_le r _) (mem_filter.mp hr).2 hpq)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- Instancia `p/q = 51/100`, `u = 51`, `v = 49`: casi todo `n < 2^{100m}` cae a `≤ 2·3^{51m} ≈ n^{0,8083}`. La
condición de Chernoff `100^100 < 2^100 · 51^51 · 49^49` se chequea por cálculo. -/
theorem korec_51_100_chernoff : (51 + 49 : ℕ) ^ 100 < 2 ^ 100 * (51 ^ 51 * 49 ^ (100 - 51)) := by norm_num

theorem korec_count_51_100 (m : ℕ) :
    ((range (2 ^ (100 * m))).filter (fun n => 2 * 3 ^ (51 * m) < T^[100 * m] n)).card * (51 ^ 51 * 49 ^ 49) ^ m
      ≤ (100 ^ 100) ^ m :=
  korec_count_gen 51 100 51 49 m (by norm_num) (by norm_num)

/-- **Korec paramétrico, forma de límite.** Si `(u+v)^q < 2^q u^p v^{q−p}`, la fracción de `n < 2^{qm}` que no llega a
`≤ 2·3^{pm}` en `qm` pasos tiende a 0. -/
theorem tendsto_korec_gen (p q u v : ℕ) (hpq : p ≤ q) (huv : v ≤ u) (hv : 0 < v)
    (hch : (u + v) ^ q < 2 ^ q * (u ^ p * v ^ (q - p))) :
    Tendsto (fun m : ℕ => ((((range (2 ^ (q * m))).filter
      (fun n => 2 * 3 ^ (p * m) < T^[q * m] n)).card : ℕ) : ℝ) / 2 ^ (q * m)) atTop (𝓝 0) := by
  have hu : 0 < u := lt_of_lt_of_le hv huv
  have hD : (0 : ℝ) < (u : ℝ) ^ p * (v : ℝ) ^ (q - p) := by positivity
  set r : ℝ := ((u : ℝ) + v) ^ q / (2 ^ q * ((u : ℝ) ^ p * (v : ℝ) ^ (q - p)))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hch
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  apply squeeze_zero (fun m => by positivity) _ hlim
  intro m
  have h := korec_count_gen p q u v m hpq huv
  have h' : ((((range (2 ^ (q * m))).filter (fun n => 2 * 3 ^ (p * m) < T^[q * m] n)).card : ℕ) : ℝ) *
      ((u : ℝ) ^ p * (v : ℝ) ^ (q - p)) ^ m ≤ (((u : ℝ) + v) ^ q) ^ m := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  have e : r ^ m * 2 ^ (q * m) = (((u : ℝ) + v) ^ q) ^ m / ((u : ℝ) ^ p * (v : ℝ) ^ (q - p)) ^ m := by
    simp only [r, div_pow, mul_pow, pow_mul]; field_simp
  rw [e, le_div_iff₀ (by positivity)]
  exact h'

/-- **Casi todo `n` cae a `≈ n^{0,8083}`** (instancia 51/100). -/
theorem tendsto_korec_51_100 :
    Tendsto (fun m : ℕ => ((((range (2 ^ (100 * m))).filter
      (fun n => 2 * 3 ^ (51 * m) < T^[100 * m] n)).card : ℕ) : ℝ) / 2 ^ (100 * m)) atTop (𝓝 0) :=
  tendsto_korec_gen 51 100 51 49 (by norm_num) (by norm_num) (by norm_num) korec_51_100_chernoff

/-- Desigualdad de Chernoff para la familia `t`: `(u+1)^{2u+2} < (u+2)^{u+2} u^u` (con `t = u + 1`), por Bernoulli. -/
lemma chernoff_family_real (u : ℕ) (hu : 1 ≤ u) :
    ((u : ℝ) + 1) ^ (2 * u + 2) < ((u : ℝ) + 2) ^ (u + 2) * (u : ℝ) ^ u := by
  set s : ℝ := (u : ℝ) + 1 with hs_def
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hs : 2 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have ha : (-2 : ℝ) ≤ -1 / s ^ 2 := by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; nlinarith
  have hb := one_add_mul_le_pow ha u
  have e1 : ((u : ℝ) + 2) ^ (u + 2) * (u : ℝ) ^ u = ((u : ℝ) + 2) ^ 2 * (((u : ℝ) + 2) * u) ^ u := by
    rw [mul_pow, pow_add]; ring
  have e2 : ((u : ℝ) + 2) * u = s ^ 2 * (1 + -1 / s ^ 2) := by
    rw [hs_def]; field_simp; ring
  have e3 : ((u : ℝ) + 1) ^ (2 * u + 2) = (s ^ 2) ^ u * s ^ 2 := by
    rw [hs_def, pow_add, pow_mul]
  rw [e1, e2, mul_pow, e3]
  have hP : 0 < (s ^ 2) ^ u := by positivity
  -- (u+2)^2 (1 - u/s^2) > s^2
  have hkey : s ^ 2 < ((u : ℝ) + 2) ^ 2 * (1 + (u : ℝ) * (-1 / s ^ 2)) := by
    have : ((u : ℝ) + 2) ^ 2 * (1 + (u : ℝ) * (-1 / s ^ 2)) = (s + 1) ^ 2 * (s ^ 2 - s + 1) / s ^ 2 := by
      rw [hs_def]; field_simp; ring
    rw [this, lt_div_iff₀ (by positivity)]
    nlinarith [hs]
  have hpos : 0 ≤ 1 + (u : ℝ) * (-1 / s ^ 2) := by
    have : (u : ℝ) * (1 / s ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    linarith [show (u : ℝ) * (-1 / s ^ 2) = -((u : ℝ) * (1 / s ^ 2)) by ring]
  calc (s ^ 2) ^ u * s ^ 2 < (s ^ 2) ^ u * (((u : ℝ) + 2) ^ 2 * (1 + (u : ℝ) * (-1 / s ^ 2))) :=
        mul_lt_mul_of_pos_left hkey hP
    _ ≤ (s ^ 2) ^ u * (((u : ℝ) + 2) ^ 2 * (1 + -1 / s ^ 2) ^ u) := by gcongr
    _ = ((u : ℝ) + 2) ^ 2 * ((s ^ 2) ^ u * (1 + -1 / s ^ 2) ^ u) := by ring

/-- **Korec (1994), exponente `log₄ 3 + ε`.** Para cada `t ≥ 2`, casi todo `n < 2^{2tm}` llega en `2tm` pasos a un valor
`≤ 2·3^{(t+1)m}`, o sea `≈ n^{(1+1/t) log₄ 3}`. Como `t` es arbitrario, el exponente baja a `log₄ 3 + ε` para todo `ε`. -/
theorem tendsto_korec (t : ℕ) (ht : 2 ≤ t) :
    Tendsto (fun m : ℕ => ((((range (2 ^ (2 * t * m))).filter
      (fun n => 2 * 3 ^ ((t + 1) * m) < T^[2 * t * m] n)).card : ℕ) : ℝ) / 2 ^ (2 * t * m)) atTop (𝓝 0) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  apply tendsto_korec_gen (u + 2) (2 * (u + 1)) (u + 2) u (by omega) (by omega) (by omega)
  have hq : 2 * (u + 1) - (u + 2) = u := by omega
  rw [hq]
  have hr := chernoff_family_real u (by omega)
  have : (((u + 2 + u) ^ (2 * (u + 1)) : ℕ) : ℝ) < ((2 ^ (2 * (u + 1)) * ((u + 2) ^ (u + 2) * u ^ u) : ℕ) : ℝ) := by
    push_cast
    have e1 : ((u : ℝ) + 2 + u) ^ (2 * (u + 1)) = 2 ^ (2 * (u + 1)) * ((u : ℝ) + 1) ^ (2 * u + 2) := by
      rw [show (u : ℝ) + 2 + u = 2 * ((u : ℝ) + 1) by ring, mul_pow]; ring
    rw [e1]
    exact mul_lt_mul_of_pos_left hr (by positivity)
  exact_mod_cast this

end TerrasDensity
