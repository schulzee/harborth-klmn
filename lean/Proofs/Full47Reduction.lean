import Full47Admissible
import ThreeOdd47LiftComplete
import TwoOdd47Reduction

namespace Harborth.Full47
open ThreeOdd47.Slot

/-- The only input for the all-odd branch is now the first division. -/
theorem odd_price (first : First.Goal) : ThreeOdd47.SPo :=
  price_of_lifts rawGoal (Transfer.of_first first)

/-- Shared transfer for the admissible spaces of the two odd-grid arguments. -/
theorem capacity (first : First.Goal) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : ThreeOdd47.B1 a b 1)
    (W : Submodule (ThreeOdd47.K a b) (ThreeOdd47.Poly a b)) (sys : W → System a b)
    (lift : ∀ f, Lift G (sys f)) (present : ∀ f, f.val = (sys f).direct)
    (mixed : ∀ f g, M G (ThreeOdd47.wz * (sys f).A.r 0 * (sys g).B.r 0) = 0) :
    Module.finrank (ThreeOdd47.K a b) W ≤ (ThreeOdd47.crossings G).card :=
  admissible_bound (Transfer.of_first first) ha hb G W sys lift present mixed

theorem of_four_inputs (two : TwoEven47.ExactGrid) (first : First.Goal)
    (pair : TwoOdd47.PairBound) (single : TwoOdd47.SingleGrid) : Formula :=
  assemble two (odd_price first) (TwoOdd47.mixed pair single)

#print axioms odd_price
#print axioms capacity
#print axioms of_four_inputs
end Harborth.Full47
