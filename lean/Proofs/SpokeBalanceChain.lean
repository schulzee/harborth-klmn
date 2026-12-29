import SpokeBalanceFill
import SpokeCoupledDefs

namespace Harborth.BasePaper.Spoke.Coupled
open Harborth.ParallelSmallOdd Harborth.Ribbon
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d h : ℕ}

lemma chain_marg (G : Grid K (2*a+1) (2*d)) (N ax ay j n : ℕ) (k : Fin (2*h+1))
    (c : cycle PL.first PL.lastV (chain G N ax ay j n k)) :
    marg (fun p => (ret G N ax ay j p).coeff n) = moving G N ax ay j n := by
  apply cycle_marg k
  have e : joinChain k (moving G N ax ay j n) (fun p => (ret G N ax ay j p).coeff n) =
      chain G N ax ay j n k := by
    funext u
    rcases u with p | ⟨i,t⟩ | ⟨t,i⟩ <;> rfl
  rwa [e]

#print axioms chain_marg
end
end Harborth.BasePaper.Spoke.Coupled
