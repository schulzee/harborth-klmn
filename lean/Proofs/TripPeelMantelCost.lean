import TripPeelWeight
import TripPeelMantel
import TripPeelTriple

namespace Harborth.TripArc.Peel
open Harborth.MainConjecture Harborth.Upper Cut Finset
open scoped Classical
noncomputable section
variable {n a b : ℕ} (D : Drawing (2*a) (2*b) n) (t : ℝ)

theorem pair_lower (ht : 0 < t) (u v w : Fin n) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (h : cross D (star u) (star v) = 0) :
    Bridge26.target a b t ≤ pairCost D t u w + pairCost D t v w := by
  let W := leaf (2*a) (2*b) t
  have nonneg (i) : 0 ≤ W i := by
    unfold W leaf
    cases finSumFinEquiv.symm i <;> simp [ht.le]
  have mass (p : ℕ) : (∑ i, W i ^ p) = 2*(a:ℝ) + 2*b*t^p := by
    rw [← Equiv.sum_comp (finSumFinEquiv (m:=2*a) (n:=2*b)),Fintype.sum_sum_type]
    simp [W,leaf]
  have one := mass 1
  simp only [pow_one] at one
  have z := weighted_mantel W nonneg (g D u v w) (triple D u v w uv uw vw h)
  rw [one,mass] at z
  simp only [W,g,Nat.cast_add,mul_add,sum_add_distrib] at z
  unfold Bridge26.target pairCost
  rw [← add_div,le_div_iff₀ ht, add_mul,div_mul_cancel₀ _ ht.ne']
  linarith only [z]

#print axioms pair_lower
end
end Harborth.TripArc.Peel
