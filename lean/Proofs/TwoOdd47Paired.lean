import TwoOdd47PairedDegenerate
import TwoOdd47PairedMoments

/-! R98 Lemma 4.8. Parametrize the paired polynomials as (H + xD, H + yD).
At marked triples H and D vanish separately. The remaining endpoint terms
couple their moment equations via x and 1/y. Scaling both by ε separates
the two systems at zero, with no extra multiplier kernel there. -/
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Module LinearMap Paired

theorem pairBound : PairBound := by
  intro a b n ha hb G v j hj
  have d := specialize_full G v (a-j) (b-j) (a+(j+1)) (b+(j+1))
  unfold full at d
  rw [multiplier_kernel,multiplier_kernel,ker_eq_bot.mpr (injectDual ha hb j),finrank_bot,
    add_zero] at d
  have h : finrank (K a b) (sys G v j 1) ≤ finrank (K a b) (sys G v j 0) :=
    (Nat.le_add_right _ _).trans d
  refine (lower G v hj).trans ?_
  exact_mod_cast h.trans (limit G v j)

#print axioms pairBound
end Harborth.TwoOdd47
