import EvenTranslatePair
import EvenFieldShift
import EvenStageStart

/-! Card #202, Lemma 4 for L=1. Shift the columns and then the rows.
Clear one common denominator at each stage and extract the top coefficient.
The argument does not require the pairing axioms. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Two Harborth.Paper2 Polynomial Shift
noncomputable section
variable {a d : ℕ}

theorem translation (D : Data.Original a d)
    (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (b : Fin (2*a)) (c : Fin (2*d)) {J : Coeff (Joint (2*a) (2*d)) a d 1}
    (hJ : J ∈ (D.along (root b c)).space a d 1 0) (ne : J ≠ 0) :
    ∃ P : Table (Joint (2*a) (2*d)) d d, P ≠ 0 ∧ TranslatedMember D b c P := by
  let _ : CharP (Joint (2*a) (2*d)) 2 := charP_genField_zmod2 _
  obtain ⟨φ,hx₁,hu₁⟩ := field_shift (2*a) (2*d) true
  obtain ⟨ψ,hx₂,hu₂⟩ := field_shift (2*a) (2*d) false
  apply Shift.both D b c J hJ ne φ ψ
  · intro i; rw [hx,hx₁]; simp [base,inc]
  · intro i; rw [hu,hu₁]; simp [base,inc]
  · intro i; rw [hx,hx₂]; simp [base,inc]
  · intro i; rw [hu,hu₂]; simp [base,inc]

#print axioms translation
end
end Harborth.EvenStage.OrderOne
