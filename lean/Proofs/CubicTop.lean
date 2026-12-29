import EvenStageKeys
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K]

def top (C : Coeff K 5 4 3) (s v y : K) :=
  ∑ t, C t * ((if t.val.1.1.val = 6 then s^t.val.1.2.val * term t.val.2 v y else 0) -
    (if t.val.2.1.val = 6 then s^t.val.2.2.val * term t.val.1 v y else 0))

end
end Harborth.BasePaper.Spoke.Cubic
