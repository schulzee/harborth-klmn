import FamilyRectangles
import EvenStageDelete
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Family Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K]

def Collapse (D : EvenStage.Data K 11 8) (t : Fin 8) (η : Fin 11 → Fin 8 → Bool) :=
  ∀ W : Fin 11 → Fin 8 → Fin 11 → K,
    (∀ j q, ∑ p, lagrangeWeight D.x p * W p j q = 0) →
    (∀ p q, ∑ j, lagrangeWeight D.u j * W p j q = 0) →
    (∀ p j, ∑ q, lagrangeWeight D.x q * W p j q = 0) →
    ∑ p, ∑ j, ∑ q, lagrangeWeight D.x p * lagrangeWeight D.u j * lagrangeWeight D.x q *
        D.matrix p t q j * W p j q =
      ∑ p, ∑ j, lagrangeWeight D.x p ^ 2 * lagrangeWeight D.u j *
        (if η p j then 1 else 0) * W p j p

end
end Harborth.BasePaper.Spoke.Cubic
