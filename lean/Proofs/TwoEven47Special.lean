import TwoEven47Forms
namespace Harborth.TwoEven47.TraceSystem
open Even47 Finset Module
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z]
    (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)
    (x : A k → Z)
abbrev ground := IntermediateField.adjoin F (Set.range l)
theorem label_mem (r : A k) : l r ∈ ground l :=
  IntermediateField.subset_adjoin F _ ⟨r,rfl⟩

theorem weight_mem {I : Type} [Fintype I] [DecidableEq I] {v : I → Z}
    (hv : ∀ i, v i ∈ ground l) (i : I) : weight v i ∈ ground l := by
  exact (ground l).prod_mem fun j _ => (ground l).inv_mem ((ground l).add_mem (hv i) (hv j))

variable (hy : ∀ c, y c ∈ ground l)
include hy

theorem coeff_mem (r : A k) (i : Right k n t) (j : Left k t) :
    coeff B l y b r i j ∈ ground l := by
  let L := ground l
  refine L.sum_mem fun c _ => L.sum_mem fun s _ => ?_
  exact L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem
    (L.mul_mem (weight_mem l hy c) (L.toSubfield.pow_mem (hy c) _))
    (weight_mem l (label_mem l) s)) (L.toSubfield.pow_mem (label_mem l s) _))
    (L.algebraMap_mem _))
    (L.mul_mem (L.toSubfield.pow_mem (label_mem l s) _) (L.toSubfield.pow_mem (hy c) _))

theorem residual_mem (r : A k) (i : Right k n t) (j : Coord k n t) :
    residual B l y b r i j ∈ ground l := by
  cases j with
  | inl j => exact coeff_mem B l y b hy r i j
  | inr j => simp only [residual,Sum.elim_inr]; split <;> simp

theorem specializeP (hx : AlgebraicIndependent F (Sum.elim x l)) (t : ℕ) :
    finrank Z (Pspace B l y b x t) ≤ finrank Z (Pspace B l y b l t) := by
  apply ThreeOdd47.specialize x l (P B l y b t) (k-1) hx
  rintro r (h|i) j
  · cases j <;> simp only [P,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
    · split
      · exact (ground l).toSubfield.pow_mem (label_mem l r) _
      · exact (ground l).zero_mem
    · exact (ground l).zero_mem
  · exact residual_mem B l y b hy r i j

theorem specializeQ (hx : AlgebraicIndependent F (Sum.elim x l)) (t : ℕ) :
    finrank Z (Qspace B l y b x t) ≤ finrank Z (Qspace B l y b l t) := by
  apply ThreeOdd47.specialize x l (Q B l y b t) (k-1) hx
  intro r i j
  simp only [Q,Matrix.of_apply]
  exact (ground l).add_mem (residual_mem B l y b hy r i j)
    ((ground l).mul_mem ((ground l).toSubfield.pow_mem (label_mem l r) _) (residual_mem B l y b hy r _ j))

#print axioms specializeP
#print axioms specializeQ
end
end Harborth.TwoEven47.TraceSystem
