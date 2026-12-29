import TenDefs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]

open Harborth.Paper2
theorem generic (D : Data (Joint 9 10) 9 10) (hx : D.x = rows _ _) (hu : D.u = cols _ _) :
    AlgebraicIndependent (ZMod 2) (Sum.elim D.x D.u) := by
  let φ := IsScalarTower.toAlgHom (ZMod 2) (MvPolynomial (Fin (9+10)) (ZMod 2)) (Joint 9 10)
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  rw [hx,hu,show Sum.elim (rows 9 10) (cols 9 10) =
    (φ ∘ MvPolynomial.X) ∘ finSumFinEquiv by funext z; cases z <;> rfl]
  exact ((MvPolynomial.algebraicIndependent_X _ _).map' inj).comp _ finSumFinEquiv.injective

theorem independent (D : Data (Joint 9 10) 9 10) (hx : D.x = rows _ _) (hu : D.u = cols _ _) :
    AlgebraicIndependent (ZMod 2) D.x ∧ ∃ F : Subfield (Joint 9 10), (∀ i, D.x i ∈ F) ∧
      AlgebraicIndependent F D.u := by
  have gen := generic D hx hu
  have flip : AlgebraicIndependent (ZMod 2) (Sum.elim D.u D.x) := by
    rw [show Sum.elim D.u D.x = Sum.elim D.x D.u ∘ Sum.swap by funext i; cases i <;> rfl]
    exact gen.comp _ (Equiv.sumComm _ _).injective
  let F := IntermediateField.adjoin (ZMod 2) (Set.range D.x)
  refine ⟨gen.comp Sum.inl Sum.inl_injective,F.toSubfield,
    fun i => IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩,?_⟩
  change AlgebraicIndependent F D.u
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp flip).2
#print axioms independent

end
end Harborth.EvenStage.Ten

