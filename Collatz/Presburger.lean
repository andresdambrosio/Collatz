import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
import Collatz.Basic

/-!
# Barrera de Presburger: ninguna función de rango definible en Presburger prueba Collatz

Una prueba de terminación "estándar" de `n ↦ T n` es una **función de rango** `f : ℕ → ℕ` que baja en cada paso
(desde algún `N` en adelante). Collatz equivale a que exista alguna (el tiempo de parada sirve). Acá probamos que
**ninguna puede ser definible en la aritmética de Presburger** (`0, 1, +, =`, sin producto), aunque se le permitan
parámetros:

* `no_presburger_ranking`: si el gráfico de `f` es definible en Presburger, no vale `f (T n) < f n` para todo `n ≥ N`.

Prueba. Por Ginsburg–Spanier (en Mathlib: `presburger.definable_iff_isSemilinearSet`), el gráfico es semilineal, y
entonces unión finita de conjuntos lineales propios `a + closure t` con `t` linealmente independiente. Como es un
gráfico, cada `t` tiene a lo sumo un vector: cada pieza es un punto o un rayo `a + k v`, sobre el que `f` es creciente
en `k`. La sombra de `−1`: con `x₀ = 2PM − 1` (`P` múltiplo de todos los pasos `v 0`), `T (T x₀) = x₀ + PM` cae en el
mismo rayo que `x₀`, más arriba, así que `f (T (T x₀)) ≥ f x₀`, contra el rango.

Alcance honesto: Presburger define exactamente las funciones eventualmente afines por clases de restos. El resultado
es un teorema de barrera sobre una clase natural de certificados (incluye toda función de rango "lineal por clases de
restos"); no dice nada sobre certificados que usen multiplicación, como el tamaño `log n` combinado con cifras.
-/

namespace Collatz.PresburgerBarrier

open Set FirstOrder Language AddSubmonoid Pointwise

/-- El gráfico de `f` como subconjunto de `ℕ²`. -/
def graph (f : ℕ → ℕ) : Set (Fin 2 → ℕ) := {v | v 1 = f (v 0)}

lemma mem_graph {f : ℕ → ℕ} {v : Fin 2 → ℕ} : v ∈ graph f ↔ v 1 = f (v 0) := Iff.rfl

/-- Dentro de un gráfico, dos puntos con la misma primera coordenada son iguales. -/
lemma graph_eq {f : ℕ → ℕ} {p q : Fin 2 → ℕ} (hp : p ∈ graph f) (hq : q ∈ graph f) (h0 : p 0 = q 0) :
    p = q := by
  funext i
  fin_cases i
  · exact h0
  · simp only [mem_graph] at hp hq
    simp [hp, hq, h0]

/-- Un conjunto lineal propio contenido en un gráfico tiene a lo sumo un generador. -/
lemma card_le_one {f : ℕ → ℕ} {a : Fin 2 → ℕ} {t : Finset (Fin 2 → ℕ)}
    (ht : LinearIndepOn ℕ id (t : Set (Fin 2 → ℕ)))
    (hsub : a +ᵥ (closure (t : Set (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) ⊆ graph f) : t.card ≤ 1 := by
  have mem : ∀ c ∈ closure (t : Set (Fin 2 → ℕ)), a + c ∈ graph f := fun c hc =>
    hsub ⟨c, hc, rfl⟩
  have h0 : a ∈ graph f := by simpa using mem 0 (zero_mem _)
  -- un generador con primera coordenada 0 sería 0
  have hz : ∀ v ∈ t, v 0 = 0 → False := by
    intro v hv hv0
    have h1 := mem v (subset_closure hv)
    have : a + v = a := graph_eq h1 h0 (by simp [hv0])
    have hv' : v = 0 := by simpa using this
    exact ht.zero_notMem_image (by simpa [hv'] using hv)
  by_contra hc
  push Not at hc
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 hc
  have hp := mem ((w 0) • v) (nsmul_mem (subset_closure hv) _)
  have hq := mem ((v 0) • w) (nsmul_mem (subset_closure hw) _)
  have heq : a + (w 0) • v = a + (v 0) • w :=
    graph_eq hp hq (by simp [Pi.add_apply, mul_comm])
  have heq' : (w 0) • v = (v 0) • w := add_left_cancel heq
  -- independencia: `Finsupp.single v (w 0) = Finsupp.single w (v 0)`
  have hinj := ht.finsuppLinearCombination_injective
  have hcomb : Finsupp.linearCombination ℕ (fun x : (t : Set (Fin 2 → ℕ)) => (x : Fin 2 → ℕ))
      (Finsupp.single ⟨v, hv⟩ (w 0)) =
      Finsupp.linearCombination ℕ (fun x : (t : Set (Fin 2 → ℕ)) => (x : Fin 2 → ℕ))
      (Finsupp.single ⟨w, hw⟩ (v 0)) := by
    simp [Finsupp.linearCombination_single, heq']
  have := hinj hcomb
  have hw0 : w 0 = 0 := by
    have := congrArg (fun g => g ⟨v, hv⟩) this
    simpa [Finsupp.single_apply, Subtype.ext_iff, hvw] using this
  exact hz w hw hw0

/-- Cada pieza lineal propia contenida en un gráfico es `{a + k • v | k}`. -/
lemma shape {f : ℕ → ℕ} {L : Set (Fin 2 → ℕ)} (hL : IsProperLinearSet L) (hsub : L ⊆ graph f) :
    ∃ a v : Fin 2 → ℕ, L = Set.range fun k : ℕ => a + k • v := by
  obtain ⟨a, t, ht, rfl⟩ := isProperLinearSet_iff.1 hL
  have hc := card_le_one ht hsub
  rcases Finset.card_le_one_iff_subset_singleton.1 hc with ⟨v, hv⟩
  rcases Finset.subset_singleton_iff.1 hv with rfl | rfl
  · refine ⟨a, 0, ?_⟩
    ext p
    simp [eq_comm]
  · refine ⟨a, v, ?_⟩
    ext p
    simp only [Finset.coe_singleton, mem_vadd_set, SetLike.mem_coe, mem_closure_singleton,
      vadd_eq_add, Set.mem_range]
    constructor
    · rintro ⟨c, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k • v, ⟨k, rfl⟩, rfl⟩

/-- **Barrera de Presburger.** Ninguna función de rango con gráfico definible en Presburger (con parámetros
cualesquiera) baja en cada paso de `T` desde algún `N` en adelante. -/
theorem no_presburger_ranking {A : Set ℕ} (f : ℕ → ℕ)
    (hf : A.Definable presburger (graph f)) (N : ℕ) : ¬ ∀ n, N ≤ n → f (T n) < f n := by
  intro H
  have hs := (presburger.definable_iff_isSemilinearSet.1 hf).isProperSemilinearSet
  obtain ⟨S, hS, hG⟩ := isProperSemilinearSet_iff.1 hs
  have hshape : ∀ L ∈ S, ∃ a v : Fin 2 → ℕ, L = Set.range fun k : ℕ => a + k • v := fun L hL =>
    shape (hS L hL) (by rw [hG]; exact Set.subset_sUnion_of_mem (by simpa using hL))
  choose! a v hav using hshape
  set B := ∑ L ∈ S, a L 0 with hB
  set P := ∏ L ∈ S, max (v L 0) 1 with hP
  have hP0 : 0 < P := Finset.prod_pos fun L _ => by omega
  set M := B + N + 1 with hM
  set x₀ := 2 * P * M - 1 with hx₀
  have hPM : 1 ≤ P * M := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hx₀' : x₀ + 1 = 2 * (P * M) := by rw [hx₀]; rw [mul_assoc]; omega
  have hodd : x₀ % 2 = 1 := by omega
  have hT1 : T x₀ = 3 * x₀ + 1 := by simp [T, hodd]
  have heven : (3 * x₀ + 1) % 2 = 0 := by omega
  have hT2 : T (T x₀) = x₀ + P * M := by rw [hT1]; simp only [T, heven, if_true]; omega
  have hge : B + N < x₀ := by
    have : M ≤ P * M := Nat.le_mul_of_pos_left M hP0
    omega
  have d1 := H x₀ (by omega)
  have d2 := H (T x₀) (by rw [hT1]; omega)
  rw [hT2] at d2
  -- el punto `(x₀, f x₀)` está en alguna pieza
  have hmem : ![x₀, f x₀] ∈ graph f := by simp [mem_graph]
  rw [hG] at hmem
  obtain ⟨L, hLS, hL⟩ := Set.mem_sUnion.1 hmem
  have hLS' : L ∈ S := by simpa using hLS
  rw [hav L hLS'] at hL
  obtain ⟨k, hk⟩ := hL
  have hk0 := congrFun hk 0
  have hk1 := congrFun hk 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    ] at hk0 hk1
  -- `a L 0 < x₀`, así que `v L 0 > 0`
  have haB : a L 0 ≤ B := Finset.single_le_sum (fun L _ => Nat.zero_le (a L 0)) hLS'
  have hv0 : 0 < v L 0 := by
    rcases Nat.eq_zero_or_pos (v L 0) with h | h
    · rw [h] at hk0; omega
    · exact h
  have hdvd : v L 0 ∣ P := by
    have := Finset.dvd_prod_of_mem (fun L => max (v L 0) 1) hLS'
    simpa [max_eq_left (show 1 ≤ v L 0 by omega)] using this
  obtain ⟨q, hq⟩ := hdvd
  -- el punto `k + q M` del mismo rayo tiene primera coordenada `x₀ + P M`
  have hmem2 : a L + (k + q * M) • v L ∈ graph f := by
    have : a L + (k + q * M) • v L ∈ L := by
      have h := hav L hLS'
      rw [Set.ext_iff] at h
      exact (h _).2 ⟨k + q * M, rfl⟩
    rw [hG]; exact Set.mem_sUnion.2 ⟨L, by simpa using hLS', this⟩
  rw [mem_graph] at hmem2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmem2
  have hx : a L 0 + (k + q * M) * v L 0 = x₀ + P * M := by rw [hq]; nlinarith [hk0]
  rw [hx] at hmem2
  have : f x₀ ≤ f (x₀ + P * M) := by
    rw [← hmem2, ← hk1]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  omega

end Collatz.PresburgerBarrier
