import TripChain
import TripCut
import TripTwoFamilies

namespace Harborth.TripArc
open Harborth.MainConjecture
variable {l m n : ℕ}

/-- Any empty part gives the bipartite problem. Any part of size two gives
the size-two theorem. Two singleton parts have a crossing-free witness. -/
theorem exact_small (h : l = 0 ∨ m = 0 ∨ n = 0 ∨ l = 2 ∨ m = 2 ∨ n = 2 ∨
    (l = 1 ∧ m = 1) ∨ (l = 1 ∧ n = 1) ∨ (m = 1 ∧ n = 1)) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n := by
  suffices lb : H l m n ≤ cr l m n from
    ⟨le_antisymm (cr_le_H l m n) lb,
      le_antisymm (Upper.rectilinear_le l m n) (lb.trans (cr_le_rectilinear l m n))⟩
  have empty (u v) : H 0 u v ≤ cr 0 u v := by
    simpa [H,Z,z] using (cut_plus_pair 0 u v).1
  by_cases a : l = 0
  · subst l; exact empty _ _
  by_cases b : m = 0
  · subst m; rw [cr_swap,H_comm_12]; exact empty _ _
  by_cases c : n = 0
  · subst n; rw [cr_rev,H_comm_13]; exact empty _ _
  rcases h with d|d|d|rfl|rfl|rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · contradiction
  · contradiction
  · contradiction
  · exact (k2mn _ _ (by omega) (by omega)).1.ge
  · rw [cr_swap,H_comm_12]; exact (k2mn _ _ (by omega) (by omega)).1.ge
  · rw [cr_rev,H_comm_13]; exact (k2mn _ _ (by omega) (by omega)).1.ge
  all_goals simp [H,z]

theorem surplus_two (D : Drawing l m n) (h : l = 2 ∨ m = 2 ∨ n = 2) :
    Cut.pureExcess D ≤ Cut.excess D :=
  (harborth_iff_surplus l m n).mp (exact_small (by tauto)).1 D

#print axioms exact_small
#print axioms surplus_two
end Harborth.TripArc
