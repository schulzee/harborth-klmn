import ParallelSmallOddLocal
import PencilProbe

namespace Harborth.ParallelSmallOdd
open Harborth.BasePaper.Pencil Harborth.Upper
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l m n b : ℕ}

lemma orientation (P : TripArc.Stars l m n) (i : Fin n) (size : l+m = 2*b+3) :
    ∃ o : Fin (2*b+3) ≃ (Fin l ⊕ Fin m), ∀ j k, j ≠ k →
      P.matrix K (starC i (o j)) (starC i (o k)) = if j < k then 1 else 0 := by
  let v : V l m n := .inr (.inr i)
  have inc (a : Fin l ⊕ Fin m) : incident v (starC i a) := by
    cases a <;> simp [incident,v,ends,starC]
  have inj : Function.Injective (starC (l:=l) (m:=m) i) := by
    rintro (a|a) (b|b) h <;> simp_all [starC]
  let f (a : Fin l ⊕ Fin m) := P.order v (other v (starC i a))
  have hf : Function.Injective f := by
    intro a b e
    obtain ⟨p,hp⟩ := other_incident (inc a)
    obtain ⟨q,hq⟩ := other_incident (inc b)
    by_cases eq : other v (starC i a) = other v (starC i b)
    · rw [← eq] at q
      exact inj (unique_edge (inc a) (inc b) p q (fun z => hp (congrArg color z)))
    exact (P.distinct _ _ _ hp hq eq e).elim
  let u := Equiv.ofInjective f hf
  let o := Fintype.orderIsoFinOfCardEq (Set.range f) (k := 2*b+3)
    (by rw [← Fintype.card_congr u]; simpa using size)
  let a := o.toEquiv.trans u.symm
  refine ⟨a,fun j k h => ?_⟩
  rw [star_order P (inc _) (inc _) (inj.ne (a.injective.ne h))]
  have e (r) : u (a r) = o r := by simp [a]
  have ord : f (a j) < f (a k) ↔ j < k := by
    change u (a j) < u (a k) ↔ _
    rw [e,e,o.lt_iff_lt]
  exact if_congr ord rfl rfl

#print axioms orientation
end
end Harborth.ParallelSmallOdd
