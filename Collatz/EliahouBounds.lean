import Collatz.Eliahou
import Collatz.CycleBound.Final

/-!
# Instancias de Eliahou paramétrico

* `syracuse_cycle_length_ge_15601_farey`: la cota de 15 601 sin la tabla de 15 600 filas (certificado de Farey
  `1054/665 < log₂ 3 < log₂(3 + 1/M) < 23673/14936`, `M = 2^20·78`). Chequeo cruzado de `CycleBound/Final.lean`.
* `cycle_period_ge_of_verified_2_71`: **condicional**. Bajo la hipótesis explícita de que todo `1 ≤ n < 2^71`
  llega a 1 (la verificación por computadora de Barina, J. Supercomputing 2025, no chequeada en Lean), todo ciclo
  no trivial tiene al menos 72 057 431 991 pasos impares (certificado `103768467013/65470613321`,
  `10439860591/6586818670`; la misma cota que Hercher 2023 con `2^68`).
-/

namespace Collatz

theorem syracuse_cycle_length_ge_15601_farey {n k : ℕ} (hn : n % 2 = 1) (hk : 0 < k)
    (h : syracuse^[k] n = n) (hne : n ≠ 1) : 15601 ≤ k :=
  syracuse_cycle_ge_of_farey (M := 2 ^ 20 * 78) (p := 1054) (q := 665) (P := 23673) (Q := 14936)
    (by norm_num) cb_descendsBelow (by norm_num) (by norm_num [su, sv, eps]) (by norm_num [su, sv, eps])
    hn hk h hne

/-- Si todo `1 ≤ n < M` llega a 1, todo impar `1 < n < M` desciende bajo Syracuse. -/
theorem descendsBelow_of_reaches {M : ℕ} (hV : ∀ n, 1 ≤ n → n < M → ∃ j, iter j n = 1) :
    DescendsBelow M := by
  intro n hn h1 hM
  obtain ⟨j, hj⟩ := hV n (by omega) hM
  rw [iter_eq_iterate] at hj
  obtain ⟨i, hi, -, -⟩ := oddPart_iterate_collatz_le hn j
  rw [hj, oddPart_of_odd (by decide : Odd 1)] at hi
  exact ⟨i, by omega⟩

theorem syracuse_cycle_length_ge_of_verified_2_71
    (hV : ∀ n, 1 ≤ n → n < 2 ^ 71 → ∃ j, iter j n = 1)
    {n k : ℕ} (hn : n % 2 = 1) (hk : 0 < k) (h : syracuse^[k] n = n) (hne : n ≠ 1) :
    72057431991 ≤ k :=
  syracuse_cycle_ge_of_farey (M := 2 ^ 71) (p := 103768467013) (q := 65470613321)
    (P := 10439860591) (Q := 6586818670)
    (by norm_num) (descendsBelow_of_reaches hV) (by norm_num) (by norm_num [su, sv, eps])
    (by norm_num [su, sv, eps]) hn hk h hne

end Collatz

/-- **Condicional a la verificación hasta `2^71`** (hipótesis explícita `hV`, no un axioma): todo ciclo no
trivial de `T` tiene período al menos 72 057 431 991. -/
theorem cycle_period_ge_of_verified_2_71
    (hV : ∀ n, 1 ≤ n → n < 2 ^ 71 → ∃ j, iter j n = 1)
    {n p : ℕ} (hn : n ≥ 1) (hp : p ≥ 1) (h : iter p n = n)
    (hnt : ¬ InTrivialCycle n) : 72057431991 ≤ p :=
  cycle_period_ge_of (fun hm hk h' hne => Collatz.syracuse_cycle_length_ge_of_verified_2_71 hV hm hk h' hne)
    hn hp h hnt
