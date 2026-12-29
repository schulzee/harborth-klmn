import Even47Trim
import Even47GridBip
namespace Harborth.Even47
open Finset

/-- Remaining independent-dimension inequality, with the retained spaces fixed. -/
def OrderedBound : Prop :=
  ∀ {a d : ℕ}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d,
    10 + 2*Cube.P a d < min a d →
    (a-1)^2*(d-1)^2 + 2*(∑ c ∈ Icc 1 (min a d-1), Limits.retained D c) ≤ gridCount D

theorem grid_of_ordered (h : OrderedBound) : OneGrid := by
  apply oneGrid_of_retained
  intro a d ha hd D N P L hl
  exact ⟨Limits.retained D,fun c _ => Limits.retained_cost D c,h ha hd D hl⟩

theorem paper_of_inputs (h : OrderedBound) (g : Parity.GridBridge) (r : Copy.Routing) :
    OneGrid ∧ Parity.T1 ∧ Parity.T2 :=
  ⟨grid_of_ordered h,Parity.both_theorems (Copy.localCopy_of_routing r) g (grid_of_ordered h)⟩

#print axioms grid_of_ordered
#print axioms paper_of_inputs
end Harborth.Even47
