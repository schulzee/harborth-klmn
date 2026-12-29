import EvenTranslateAxes
import EvenTranslateOrigTwo
import EvenTranslateFinal
import EvenFieldShift
import EvenStageStart

/-! Card #202, Lemma 4, order two. Two successive shifts give the full
dimension inequality on the column-first support. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper2 Polynomial Shift Module
noncomputable section
variable {a d : ℕ}

theorem Shift.rank_both {K : Type} [Field K] [CharP K 2]
    (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d)) (ha : 3 ≤ a) (hd : 3 ≤ d)
    (φ ψ : K →+* Fr K) (hx : ∀ i, φ (D.x i) = base (D.x i))
    (hu : ∀ i, φ (D.u i) = base (D.u i) + inc X)
    (hx' : ∀ i, ψ (D.x i) = base (D.x i) + inc X)
    (hu' : ∀ i, ψ (D.u i) = base (D.u i)) :
    finrank K ((D.along (root b c)).space a d 2 0) ≤
    finrank K (Harborth.EvenScalar.Grid.space D b c) := by
  refine (rank_original D b c).trans (le_trans ?_ (rank_final D b c ha hd))
  refine le_trans (rank_col D b c _ (fun i j k l => RowHit K d a 2 k i l j) φ hx hu ?_)
    (rank_row D b c _ _ ψ hx' hu' ?_)
  · intro i j k l src
    obtain ⟨m,n,c,e,hh,deg,t⟩ := src
    refine ⟨m,n,c,e,?_,deg,t⟩
    intro f hf
    obtain ⟨p,q,eq,le,u⟩ := hh f hf
    refine ⟨q.val,le,?_⟩
    rw [← eq]
    unfold orig caps at *
    omega
  · intro i j k l src
    obtain ⟨m,n,c,e,hh,deg,t⟩ := src
    refine ⟨m,n,c,e,?_,deg,t⟩
    intro f hf
    obtain ⟨p,q,eq,le,u⟩ := hh f hf
    rw [← eq]
    exact ⟨q.val,le,u⟩

theorem translation_two (D : Data.Original a d)
    (hx : D.x = rows _ _) (hu : D.u = cols _ _) (ha : 3 ≤ a) (hd : 3 ≤ d)
    (b : Fin (2*a)) (c : Fin (2*d)) :
    finrank (Joint (2*a) (2*d)) ((D.along (root b c)).space a d 2 0) ≤
    finrank (Joint (2*a) (2*d)) (Harborth.EvenScalar.Grid.space D b c) := by
  let _ : CharP (Joint (2*a) (2*d)) 2 := charP_genField_zmod2 _
  obtain ⟨φ,hx₁,hu₁⟩ := field_shift (2*a) (2*d) true
  obtain ⟨ψ,hx₂,hu₂⟩ := field_shift (2*a) (2*d) false
  apply Shift.rank_both D b c ha hd φ ψ
  · intro i; rw [hx,hx₁]; simp [base,inc]
  · intro i; rw [hu,hu₁]; simp [base,inc]
  · intro i; rw [hx,hx₂]; simp [base,inc]
  · intro i; rw [hu,hu₂]; simp [base,inc]

#print axioms Shift.rank_both
#print axioms translation_two
end
end Harborth.EvenStage.OrderOne

