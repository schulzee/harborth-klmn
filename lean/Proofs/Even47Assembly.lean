import Even47Induction
import Even47FanFinal

namespace Harborth.Even47
open Ordered

def OnLarge (P : ∀ {a d : ℕ}, B1 a d → 0 < a → Prop) : Prop :=
  ∀ {a d : ℕ}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d,
    10 + 2*Cube.P a d < min a d → ∀ ha : 0 < a, P D ha

theorem grid_of_steps (half : OnLarge @HalfStep) (sq : OnLarge @SquareStep) : OneGrid := by
  apply one_grid_of_alternating
  intro a d aa dd D hl ha
  exact alternating_of_steps aa dd (half aa dd D hl ha) (sq aa dd D hl ha)

theorem paper_of_steps (half : OnLarge @HalfStep) (sq : OnLarge @SquareStep)
    (g : Parity.GridBridge) : OneGrid ∧ Parity.T1 ∧ Parity.T2 :=
  ⟨grid_of_steps half sq,Fan.both g (grid_of_steps half sq)⟩

#print axioms grid_of_steps
#print axioms paper_of_steps
end Harborth.Even47
