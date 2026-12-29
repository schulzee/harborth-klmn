import TenTwice
import EvenFieldShift
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]
open Polynomial
set_option maxHeartbeats 1600000

open Eight.Odd Harborth.Paper2

lemma original_fit [CharP K 2] (D : Data K 9 10) (r : Row) (t : Col)
    {J : Coeff K 4 5 2} (hJ : J ∈ (D.along (root r t)).space 4 5 2 1) (ne : J ≠ 0) :
    ∃ A : Arr K, Fits (D.along (root r t)) A ∧ Original A ∧ A ≠ 0 := by
  obtain ⟨A,nz,alt,origA,ev⟩ := Eight.Original.encode J ne
  refine ⟨A,⟨?_,alt,?_,?_⟩,origA,nz⟩
  · intro i j k l h
    have d := origA i j k l h
    unfold orig caps at d
    unfold Cap
    omega
  · intro p i q j pn ij bit
    exact (ev _ _ _ _).trans (hJ.1 p i q j pn ij bit)
  · intro c hc p q k l hp hq hk hl
    have h := hJ.2 c hc p q k l hp hq (by omega) (by omega)
    rw [← keySum_orig (a:=4) (d:=5),keySum_quad] at h
    rw [show eval A = EvenStage.eval J from funext fun _ => funext fun _ =>
      funext fun _ => funext fun _ => ev _ _ _ _]
    exact h

theorem translation (D : Data (Joint 9 10) 9 10) (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (r : Row) (t : Col) {J : Coeff (Joint 9 10) 4 5 2}
    (hJ : J ∈ (D.along (root r t)).space 4 5 2 1) (ne : J ≠ 0) :
    ∃ A : Arr (Joint 9 10), A ≠ 0 ∧ Fits (D.along (root r t)) A ∧ Final A ∧
      (CaseI D r t A ∨ CaseII D r t A) := by
  let := charP_genField_zmod2 (9+10)
  obtain ⟨A,fit,cap,nz⟩ := original_fit D r t hJ ne
  obtain ⟨φ,hx₁,hu₁⟩ := OrderOne.field_shift 9 10 true
  obtain ⟨ψ,hx₂,hu₂⟩ := OrderOne.field_shift 9 10 false
  apply twice fit cap nz φ ψ
  · intro i; rw [hx,hx₁]; simp [base,inc]
  · intro i; rw [hu,hu₁]; simp [base,inc]
  · intro i; rw [hx,hx₂]; simp [base,inc]
  · intro i; rw [hu,hu₂]; simp [base,inc]
#print axioms translation

end
end Harborth.EvenStage.Ten

