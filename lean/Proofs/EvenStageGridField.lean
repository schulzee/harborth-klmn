import EvenStageRowTranslation
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Algebraic independence of the generic projective row labels over
the field of all column and centre labels. -/
namespace Harborth.BasePaper.Spoke
open Harborth.Paper2 Harborth.Upper Pencil
noncomputable section

theorem grid_row_subfield (a d h : ℕ) :
    ∃ F : Subfield (Base a d h), (∀ j, (grid a d h).t j ∈ F) ∧
      AlgebraicIndependent F (grid a d h).s := by
  let L := generic (2*a+1) (2*d) (2*h+1)
  let x := Sum.elim L.t L.w
  have independent : AlgebraicIndependent (ZMod 2) (Sum.elim L.s x) :=
    generic_indep _ _ _
  let F := IntermediateField.adjoin (ZMod 2) (Set.range x)
  refine ⟨F.toSubfield,fun j => IntermediateField.subset_adjoin _ _ ⟨.inl j,rfl⟩,?_⟩
  change AlgebraicIndependent F L.s
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp independent).2

theorem grid_cols_alg_independent (a d h : ℕ) :
    AlgebraicIndependent (ZMod 2) (grid a d h).t :=
  ((generic_indep (2*a+1) (2*d) (2*h+1)).comp Sum.inr Sum.inr_injective).comp
    Sum.inl Sum.inl_injective

theorem grid_rows_map (a d h : ℕ) :
    ∃ φ : GenField (2*a+1) (ZMod 2) →+* Base a d h,
      (grid a d h).s = φ ∘ genNodes (2*a+1) (ZMod 2) := by
  let g : MvPolynomial (Fin (2*a+1)) (ZMod 2) →+* Base a d h :=
    (MvPolynomial.aeval (R:=ZMod 2) (grid a d h).s).toRingHom
  have inj : Function.Injective g :=
    (generic_indep (2*a+1) (2*d) (2*h+1)).comp Sum.inl Sum.inl_injective
  refine ⟨IsFractionRing.lift inj,?_⟩
  funext i
  rw [Function.comp_apply,genNodes,IsFractionRing.lift_algebraMap]
  exact (MvPolynomial.aeval_X _ _).symm

#print axioms grid_row_subfield
#print axioms grid_cols_alg_independent
#print axioms grid_rows_map
end
end Harborth.BasePaper.Spoke
