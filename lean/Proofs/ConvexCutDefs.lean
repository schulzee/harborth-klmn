import SpokeExtractBox
import EvenStageExchange
import SymmetricEvenDetector

/-! The four coefficient bounds for the convex grid argument, independent
of the pole order and the current number of coefficient slots. -/
namespace Harborth.BasePaper.Spoke.Convex
open Harborth.Paper1 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K] {a d c n : ℕ}

def Caps (a d : ℕ) (J : Extract.Box K c n) := ∀ f g e h, J f g e h ≠ 0 →
    f.val+g.val+2 ≤ 2*d ∧ e.val+h.val+2 ≤ 2*a ∧
    f.val+h.val+3 ≤ a+d ∧ e.val+g.val+3 ≤ a+d

variable (u : Fin (2*a+1) → K) (t : Fin (2*d) → K)
    (R : Pairing K (2*a+1) (2*d)) (J : Extract.Box K c n)

def OffRow := ∀ i j, i ≠ j → ∀ x y,
  (t x + t y) * Extract.val J (t x) (u i) (t y) (u j) * R i x j y = 0

end
end Harborth.BasePaper.Spoke.Convex
