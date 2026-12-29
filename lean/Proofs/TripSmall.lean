import TripOne
import TripExact
namespace Harborth.TripArc
open Harborth.MainConjecture
variable {l m n : ℕ}

theorem exact_through_two (h : min l (min m n) ≤ 2) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n := by
  suffices b : cr l m n = H l m n from
    ⟨b, le_antisymm (Upper.rectilinear_le _ _ _) (b.ge.trans (cr_le_rectilinear _ _ _))⟩
  by_cases a : l = 1
  · subst l; exact cr_one _ _
  by_cases b : m = 1
  · subst m; rw [cr_swap,H_comm_12]; exact cr_one _ _
  by_cases c : n = 1
  · subst n; rw [cr_rev,H_comm_13]; exact cr_one _ _
  exact (exact_small (by omega)).1

theorem small_surplus (D : Drawing l m n) (h : min l (min m n) ≤ 2) :
    Cut.pureExcess D ≤ Cut.excess D :=
  (harborth_iff_surplus l m n).mp (exact_through_two h).1 D

#print axioms exact_through_two
#print axioms small_surplus
end Harborth.TripArc
