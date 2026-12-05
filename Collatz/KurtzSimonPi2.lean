import Collatz.KurtzSimon

/-!
# Kurtz–Simon: Π₂-completitud

`Collatz/KurtzSimon.lean` da la reducción computable desde la totalidad (`allReachOne_iff_total`).
Acá cerramos lo que faltaba: una definición explícita de la clase Π₂ (forma normal de Kleene,
`P x ↔ ∀ y, ∃ z, R x y z` con `R` primitiva recursiva) y la prueba de que

* `allReachOne_pi2`: "toda órbita llega a 1" (para funciones afines presentadas por residuos) es Π₂;
* `pi2_le_allReachOne`: todo conjunto Π₂ de naturales se reduce computablemente a él;
* `allReachOne_pi2Complete`: ambas cosas juntas.

La dureza pasa por la totalidad: `x ↦` código de `y ↦ μz. R x y z` (s-m-n con `Code.curry`), que es total
sii `∀ y, ∃ z, R x y z`; después, la reducción de Kurtz–Simon.
-/

namespace Conway

open Nat.Partrec (Code)
open Encodable

/-- Clase Π₂ de la jerarquía aritmética, en forma normal: `P x ↔ ∀ y, ∃ z, R x y z = true` con `R`
primitiva recursiva. -/
def IsPi2 {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → ℕ → Bool, Primrec (fun q : α × ℕ × ℕ => R q.1 q.2.1 q.2.2) ∧
    ∀ x, P x ↔ ∀ y, ∃ z, R x y z = true

/-- Reducción many-one computable. -/
def ManyOneLe {α β : Type*} [Primcodable α] [Primcodable β] (P : α → Prop) (Q : β → Prop) : Prop :=
  ∃ f : α → β, Computable f ∧ ∀ x, P x ↔ Q (f x)

/-- Π₂-completo: está en Π₂ y todo conjunto Π₂ de naturales se reduce a él. -/
def Pi2Complete {β : Type*} [Primcodable β] (Q : β → Prop) : Prop :=
  IsPi2 Q ∧ ∀ P : ℕ → Prop, IsPi2 P → ManyOneLe P Q

/-! ## Dureza: todo Π₂ se reduce a la totalidad, y de ahí a `AllReachOne` -/

theorem pi2_le_total {P : ℕ → Prop} (hP : IsPi2 P) :
    ∃ f : ℕ → Code, Computable f ∧ ∀ x, P x ↔ ∀ y, ((f x).eval y).Dom := by
  obtain ⟨R, hR, hPR⟩ := hP
  -- g ⟨x, y⟩ = μz. R x y z
  let g : ℕ →. ℕ := fun p => Nat.rfind fun z => Part.some (R p.unpair.1 p.unpair.2 z)
  have hg : Partrec g := by
    refine Partrec.rfind ?_
    refine Computable.partrec ?_
    have h3 : Primrec fun q : ℕ × ℕ => (q.1.unpair.1, q.1.unpair.2, q.2) :=
      Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd)
    exact (hR.comp h3).to_comp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨fun x => Code.curry c x,
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp, fun x => ?_⟩
  rw [hPR]
  refine forall_congr' fun y => ?_
  rw [Nat.Partrec.Code.eval_curry, hc]
  simp only [g, Nat.unpair_pair]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by simp [hz], fun _ _ => trivial⟩
  · rintro ⟨z, hz, -⟩
    exact ⟨z, (Part.mem_some_iff.1 hz).symm⟩

theorem pi2_le_allReachOne {P : ℕ → Prop} (hP : IsPi2 P) : ManyOneLe P AllReachOne := by
  obtain ⟨f, hf, hfP⟩ := pi2_le_total hP
  obtain ⟨ι, hι, hiff, -⟩ := allReachOne_iff_total
  exact ⟨fun x => ι (f x), hι.comp hf, fun x => (hfP x).trans (hiff (f x)).symm⟩

/-! ## Pertenencia: `AllReachOne` es Π₂ -/

theorem primrec_agcf :
    Primrec fun q : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ => agcf q.1.1 q.1.2 q.2 := by
  unfold agcf
  have he : Primrec fun q : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ => q.1.2.getD (q.2 % q.1.1) (1, 0, 1) :=
    Primrec.list_getD (1, 0, 1) |>.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_mod.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  exact Primrec.nat_div.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp he) Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp he)))
    (Primrec.snd.comp (Primrec.snd.comp he))

theorem allReachOne_pi2 : IsPi2 AllReachOne := by
  refine ⟨fun p n i => n == 0 || (agcf p.1 p.2)^[i] n == 1, ?_, fun p => ?_⟩
  · have hit : Primrec fun q : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ × ℕ =>
        (fun m => agcf q.1.1 q.1.2 m)^[q.2.2] q.2.1 :=
      Primrec.nat_iterate (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
        (primrec_agcf.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
    exact Primrec.or.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (Primrec.beq.comp hit (Primrec.const 1))
  · constructor
    · intro h n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, by simp⟩
      · obtain ⟨i, hi⟩ := h n hn
        exact ⟨i, by simp [hi]⟩
    · intro h n hn
      obtain ⟨i, hi⟩ := h n
      refine ⟨i, ?_⟩
      simpa [Nat.pos_iff_ne_zero.1 hn] using hi

/-- **Kurtz–Simon (2007), forma completa:** "toda órbita llega a 1" para funciones afines
presentadas por residuos es Π₂-completo. -/
theorem allReachOne_pi2Complete : Pi2Complete AllReachOne :=
  ⟨allReachOne_pi2, fun _ hP => pi2_le_allReachOne hP⟩

end Conway
