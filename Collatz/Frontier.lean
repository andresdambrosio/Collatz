import Collatz.Reductions
import Collatz.Rewriting
import Collatz.Rewriting.AllWords
import Collatz.Density
import Collatz.TerrasBridge
import Collatz.CycleBound34Period
import Collatz.EliahouBounds
import Collatz.Steiner
import Collatz.TwoCycle
import Collatz.RunCycle
import Collatz.MixedPoint
import Collatz.KurtzSimonPi2
import Collatz.LaurentCycles
import Collatz.ThreeCycle
import Collatz.Presburger

/-!
# Atlas de la frontera

Este archivo reúne en un solo lugar lo que sigue abierto y las reducciones verificadas entre esos enunciados.
No prueba nada nuevo sobre Collatz y **no contiene `sorry`**. Cada enunciado abierto aparece como una `def`
de tipo `Prop` (no como teorema), y cada flecha entre ellos es un teorema ya demostrado en otro archivo,
reexportado acá con un nombre corto.

Leyenda de los comentarios: **abierto** (nadie lo sabe probar), **literatura** (resultado publicado que
usamos como hipótesis explícita, sin formalizar), **cómputo externo** (verificación numérica de terceros
que usamos como hipótesis explícita).

## Mapa
* Collatz ⟺ sin ciclos no triviales ∧ sin órbitas divergentes ⟺ terminación del SRS de
  Yolcu–Aaronson–Heule (con una o con todas las palabras): `collatz_tfae`.
* "Todo `n > 1` desciende" ⟹ Collatz (`allDescend_collatz`). El conjunto de los que no descienden tiene
  densidad 0 (Terras, `nonDesc_density_zero`).
* Con la densidad positiva de predecesores (M2 de ProofAtlas, hipótesis `PredDensity`):
  Collatz ⟺ los que llegan a 1 tienen densidad 1 (`collatz_iff_density_one'`).
* Ciclos: período ≥ 190 537 (incondicional, `native_decide`), ≥ 72 057 431 991 si todo `n < 2⁷¹` llega
  a 1 (Barina, cómputo externo); no hay 1-, 2- ni 3-ciclos si vale la cota de Laurent (2008) para dos logaritmos
  (literatura, sin umbral; `no_one_cycle_laurent`, `no_two_cycle_laurent`, `no_three_cycle_laurent`) o la de Rhin (1987, con umbral no
  verificado). `m`-ciclos con `m ≥ 4`: abierto acá (el mismo método daría `m = 4`, ver `ThreeCycle`).
* Barreras (teoremas sobre los métodos, no sobre la conjetura): descenso de radio fijo
  (`Mixed.no_bounded_descent`), funciones de rango definibles en Presburger (`no_presburger_ranking`) y
  Π₂-completitud de la versión afín general (`Conway.allReachOne_pi2Complete`).
-/

namespace Frontier

/-! ## Enunciados abiertos -/

/-- **Abierto.** La conjetura. -/
abbrev Conjecture : Prop := Collatz

/-- **Abierto.** No hay ciclos distintos de `1 → 4 → 2 → 1`. -/
abbrev NoCycles : Prop := NoNontrivialCycles

/-- **Abierto.** Toda órbita está acotada. -/
abbrev NoDivergence : Prop := NoDivergentOrbits

/-- **Abierto** (equivale a Collatz, ver `allDescend_collatz`). Todo `n > 1` baja de sí mismo en el
mapa acelerado. -/
def AllDescend : Prop := ∀ n, n > 1 → TerrasDensity.Desc n

/-- **Abierto en general.** No hay `m`-ciclos (ciclos con exactamente `m` tramos de impares) para un `m`
dado. Para `m = 1, 2` lo tenemos condicional a Rhin; Simons–de Weger (2005) llegan a `m ≤ 68` con Baker y
reducción de redes, fuera de lo formalizado acá. -/
def NoMCycles (m : ℕ) : Prop :=
  ∀ (n : ℕ) (rs : List (ℕ × ℕ)), 0 < n → rs.length = m → Collatz.RunCycle.RunsFrom n rs n → n = 1

/-- **Literatura** (Rhin 1987, vía Steiner 1977): forma lineal en `log 2`, `log 3`. Hipótesis explícita. -/
abbrev Rhin : Prop := Steiner.RhinBound 241

/-- **Literatura** (Laurent 2008, formas lineales en dos logaritmos; vale para todo `H`). Hipótesis explícita. -/
abbrev Laurent : Prop := Collatz.Laurent.LaurentBound

/-- **Cómputo externo** (Barina 2025): todo `n < 2⁷¹` llega a 1. Hipótesis explícita. -/
def Verified71 : Prop := ∀ n, 1 ≤ n → n < 2 ^ 71 → ∃ j, iter j n = 1

/-- **Literatura** (ProofAtlas, M2; verificado en Lean fuera de este repo): densidad positiva de
predecesores. -/
abbrev M2 : Prop := PredDensity

/-! ## Reducciones verificadas -/

/-- Cuatro formas equivalentes de la conjetura. -/
theorem collatz_tfae :
    [Conjecture, NoCycles ∧ NoDivergence, SRS.Terminates, SRS.TerminatesAll].TFAE := by
  tfae_have 1 ↔ 2 := collatz_iff
  tfae_have 1 ↔ 3 := collatz_iff_terminates
  tfae_have 1 ↔ 4 := collatz_iff_terminatesAll
  tfae_finish

theorem allDescend_collatz : AllDescend → Conjecture := TerrasDensity.collatz_of_all_desc

/-- Terras: los que no descienden tienen densidad 0. -/
theorem nonDesc_density_zero :
    Filter.Tendsto (fun N : ℕ => (TerrasDensity.nonDesc N : ℝ) / N) Filter.atTop (nhds 0) :=
  TerrasDensity.tendsto_nonDesc

theorem collatz_iff_density_one' (H : M2) :
    Conjecture ↔ Filter.Tendsto (fun x : ℕ => (reachCount x : ℝ) / x) Filter.atTop (nhds 1) :=
  collatz_iff_density_one H

/-- Incondicional: un ciclo no trivial tiene período ≥ 190 537. -/
theorem cycle_period_ge {n p : ℕ} (hn : n ≥ 1) (hp : p ≥ 1) (h : iter p n = n)
    (hnt : ¬ InTrivialCycle n) : 190537 ≤ p :=
  cycle_period_ge_190537 hn hp h hnt

/-- Con el cómputo de Barina: período ≥ 72 057 431 991. -/
theorem cycle_period_ge_of_71 (hV : Verified71) {n p : ℕ} (hn : n ≥ 1) (hp : p ≥ 1)
    (h : iter p n = n) (hnt : ¬ InTrivialCycle n) : 72057431991 ≤ p :=
  cycle_period_ge_of_verified_2_71 hV hn hp h hnt

/-- Con Rhin: no hay 1-ciclos no triviales (Steiner). -/
theorem no_one_cycle (hR : Rhin) {n k l : ℕ} (H : Steiner.IsOneCycle n k l) :
    n = 1 ∧ k = 1 ∧ l = 1 :=
  Steiner.no_one_cycle le_rfl hR H

/-- Con Rhin: no hay 2-ciclos. -/
theorem no_two_cycle (hR : Rhin) {n k₁ l₁ k₂ l₂ : ℕ}
    (H : Collatz.TwoCycle.IsTwoCycle n k₁ l₁ k₂ l₂) (hne : n ≠ 1) : False :=
  Collatz.TwoCycle.no_two_cycle (by norm_num) hR H hne

/-- Con Laurent: no hay 1-ciclos no triviales (usa `native_decide`: `K ≥ 190 537`). -/
theorem no_one_cycle_laurent (hL : Laurent) {n k l : ℕ} (H : Steiner.IsOneCycle n k l) :
    n = 1 ∧ k = 1 ∧ l = 1 :=
  Collatz.Laurent.no_one_cycle hL H

/-- Con Laurent: no hay 2-ciclos (usa `native_decide`: `K ≥ 190 537`). -/
theorem no_two_cycle_laurent (hL : Laurent) {n k₁ l₁ k₂ l₂ : ℕ}
    (H : Collatz.TwoCycle.IsTwoCycle n k₁ l₁ k₂ l₂) (hne : n ≠ 1) : False :=
  Collatz.Laurent.no_two_cycle hL H hne

/-- Con Laurent: no hay 3-ciclos (lema G3, usa `native_decide`: `K ≥ 190 537`). -/
theorem no_three_cycle_laurent (hL : Laurent) {n k₁ l₁ k₂ l₂ k₃ l₃ : ℕ}
    (H : Collatz.ThreeCycle.IsThreeCycle n k₁ l₁ k₂ l₂ k₃ l₃) (hne : n ≠ 1) : False :=
  Collatz.ThreeCycle.no_three_cycle hL H hne

/-! ## Barreras (sobre los métodos) -/

/-- Ninguna función de rango con gráfico definible en Presburger baja en cada paso de `T`. -/
theorem no_presburger_ranking {A : Set ℕ} (f : ℕ → ℕ)
    (hf : A.Definable FirstOrder.Language.presburger (Collatz.PresburgerBarrier.graph f)) (N : ℕ) :
    ¬ ∀ n, N ≤ n → f (T n) < f n :=
  Collatz.PresburgerBarrier.no_presburger_ranking f hf N

/-- Ningún descenso de radio fijo en el grafo no dirigido alcanza. -/
theorem no_bounded_descent (R : ℕ) :
    ¬ ∀ n, 2 ≤ n → ∃ k z, k ≤ R ∧ Mixed.Ball n k z ∧ z < n :=
  Mixed.no_bounded_descent R

/-- La versión general (funciones afines por residuos) es Π₂-completa: no hay método uniforme. -/
theorem affine_pi2Complete : Conway.Pi2Complete Conway.AllReachOne :=
  Conway.allReachOne_pi2Complete

end Frontier
