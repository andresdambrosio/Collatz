import Collatz.Basic
import Collatz.Terras

/-!
# Terras y la conjetura: el conjunto de contraejemplos mínimos posibles

`TerrasDensity.Desc` usa el mapa acelerado `Collatz.T`. Cada paso acelerado es uno o dos pasos del mapa clásico `T`
de la raíz, así que "todo `n > 1` desciende" implica Collatz (`collatz_of_all_desc`, vía `collatz_of_descent`).

Junto con `TerrasDensity.tendsto_nonDesc`: los `n` que no descienden (entre ellos, el menor contraejemplo si lo hubiera)
forman un conjunto de densidad 0. Collatz es exactamente que ese conjunto sea `{0, 1}`.
-/

namespace TerrasDensity

/-- Un paso acelerado es una o dos iteraciones del mapa clásico. -/
lemma accel_eq_iter (y : ℕ) : ∃ j, iter j y = Collatz.T y := by
  by_cases h : y % 2 = 0
  · refine ⟨1, ?_⟩
    simp [iter, _root_.T, Collatz.T, h]
  · refine ⟨2, ?_⟩
    have e : (3 * y + 1) % 2 = 0 := by omega
    simp [iter, _root_.T, Collatz.T, h, e]

lemma accel_iter_eq_iter (n : ℕ) : ∀ i, ∃ j, iter j n = Collatz.T^[i] n
  | 0 => ⟨0, rfl⟩
  | i + 1 => by
    obtain ⟨j, hj⟩ := accel_iter_eq_iter n i
    obtain ⟨j', hj'⟩ := accel_eq_iter (Collatz.T^[i] n)
    exact ⟨j + j', by rw [iter_add, hj, hj', Function.iterate_succ_apply']⟩

lemma accel_iter_pos {n : ℕ} (hn : 0 < n) : ∀ i, 0 < Collatz.T^[i] n
  | 0 => hn
  | i + 1 => by
    rw [Function.iterate_succ_apply']; exact Collatz.T_pos (accel_iter_pos hn i)

/-- **Reducción.** Si todo `n > 1` desciende (en el mapa acelerado), vale Collatz. -/
theorem collatz_of_all_desc (H : ∀ n, n > 1 → Desc n) : Collatz := by
  apply collatz_of_descent
  intro n hn
  obtain ⟨i, hi⟩ := H n hn
  obtain ⟨j, hj⟩ := accel_iter_eq_iter n i
  exact ⟨j, by rw [hj]; exact hi, by rw [hj]; exact accel_iter_pos (by omega) i⟩

end TerrasDensity
