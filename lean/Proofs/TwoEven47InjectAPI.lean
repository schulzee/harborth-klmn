import TwoEven47InjectCore
import TwoEven47MaskCol
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}

def Start (G : B1 a b) (T : Tail a b) (J : Poly a b) : Prop :=
  ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
    col G (J * mono g y e h) = M G ((mono e y g h + mono g y e h) * T.r 0)

structure Ready (G : B1 a b) (T : Tail a b) (J : Poly a b) extends Core G T J where
  alt : diag J = 0
  start : Start G T J

end
end Harborth.TwoEven47.Inject
