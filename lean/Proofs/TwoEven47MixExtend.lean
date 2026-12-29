import TwoEven47GridAPI
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path

variable {k : ℕ} {D : B1 a d} {z z' : ℕ → Slot a d}

def extendA (A : ReadyA D j z) : Prop :=
  ∃ U : ℕ → Slot a d, U 0 = Special.xi a d * tail j 0 A.e ∧
    (∀ n L, L ∈ spanOf (box a d j) → (∀ p q r, L q p q r = 0) → M D (U n * L) = 0) ∧
    (∀ n, U (n+1) + V a d * U n ∈ spanOf (boxB a d 1)) ∧
    (∀ n p q t, (U (n+1) + V a d * U n) q p t p = 0)

end
end Harborth.TwoEven47.Positive
