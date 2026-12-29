import Even47DirectSum
namespace Harborth.Even47
open Ordered

/-- Proposition 9.24 restricted to the sizes outside the elementary bound. -/
def LargeAlternating : Prop :=
  ∀ {a d : ℕ}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d,
    10 + 2*Cube.P a d < min a d → ∀ ha : 0 < a, AlternatingKernel D ha

theorem injectivity_of_alternating (h : LargeAlternating) : Injectivity := by
  intro a d aa dd D big
  exact injective_of_alt aa dd (h aa dd D big (by omega))

theorem one_grid_of_alternating (h : LargeAlternating) : OneGrid :=
  grid_of_injective (injectivity_of_alternating h)

theorem paper_of_alternating (h : LargeAlternating) (g : Parity.GridBridge)
    (ends : Band.Endpoints) : OneGrid ∧ Parity.T1 ∧ Parity.T2 :=
  paper_of_three (injectivity_of_alternating h) g (Band.polygonalRouting_of_endpoints ends)

#print axioms injectivity_of_alternating
#print axioms one_grid_of_alternating
#print axioms paper_of_alternating
end Harborth.Even47
