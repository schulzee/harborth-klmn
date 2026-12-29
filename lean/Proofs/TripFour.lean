import TripFamilies
import FourColumnInversionEnd
namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper Harborth.BasePaper.Pencil

theorem small_inputs : Small ConditionI where
  one he ho := small_condition (by decide) (by decide) he ho
  three he ho _ := small_condition (by decide) (by decide) he ho
  four hx _ ho _ := by
    obtain ⟨a,rfl⟩ := oddRep hx
    obtain ⟨h,rfl⟩ := oddRep ho
    exact Spoke.condition_four a h

theorem k4mn (m n : ℕ) :
    cr 4 m n = H 4 m n ∧ Upper.rectilinear 4 m n = H 4 m n := by
  by_cases low : min 4 (min m n) ≤ 3
  · exact exact_through_three low
  exact baseReal concrete_projective small_inputs (by decide) (by omega) (by omega) (.inl le_rfl)

theorem exact_through_four {l m n : ℕ} (h : min l (min m n) ≤ 4) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n := by
  by_cases low : min l (min m n) ≤ 3
  · exact exact_through_three low
  suffices b : cr l m n = H l m n from
    ⟨b, le_antisymm (Upper.rectilinear_le _ _ _) (b.ge.trans (cr_le_rectilinear _ _ _))⟩
  rcases (show l = 4 ∨ m = 4 ∨ n = 4 by omega) with rfl|rfl|rfl
  · exact (k4mn _ _).1
  · rw [cr_swap,H_comm_12]; exact (k4mn _ _).1
  · rw [cr_rev,H_comm_13]; exact (k4mn _ _).1

theorem k5_odd (a b : ℕ) :
    cr 5 (2*a+1) (2*b+1) = H 5 (2*a+1) (2*b+1) ∧
    Upper.rectilinear 5 (2*a+1) (2*b+1) = H 5 (2*a+1) (2*b+1) :=
  baseReal concrete_projective small_inputs (by decide) (by omega) (by omega)
    (.inr ⟨rfl,by omega,by omega⟩)

#print axioms small_inputs
#print axioms k4mn
#print axioms exact_through_four
#print axioms k5_odd
end Harborth.TripArc
