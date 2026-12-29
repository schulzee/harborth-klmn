import Even47SquareJoin
import Even47KeysCancel

namespace Harborth.Even47
open Ordered
variable {a d : ℕ}

theorem square_identity (aa : 2 ≤ a) (dd : 2 ≤ d) (D : B1 a d) (ha : 0 < a) :
    SquareStep D ha := by
  apply square_of_mixed aa dd
  intro X hx i j c t _ _ hc ht
  exact cancel_mixed aa dd hx hc ht i j

theorem alternating (aa : 2 ≤ a) (dd : 2 ≤ d) (D : B1 a d) (ha : 0 < a) :
    AlternatingKernel D ha :=
  alternating_of_steps aa dd (half_step (by omega)) (square_identity aa dd D ha)

/-- Theorem 3, frozen version 1. -/
theorem one_grid : OneGrid :=
  grid_of_square (fun aa dd D _ ha => square_identity aa dd D ha)

theorem paper_of_bridge (g : Parity.GridBridge) : Parity.T1 ∧ Parity.T2 :=
  Fan.both g one_grid

#print axioms square_identity
#print axioms alternating
#print axioms one_grid
#print axioms paper_of_bridge
end Harborth.Even47
