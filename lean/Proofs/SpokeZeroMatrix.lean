import SpokeZeroTest

namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd
noncomputable section
variable {d h : ℕ} {K : Type} [Field K] [CharP K 2]

/-- With one horizontal terminal, no radial exponent exceeds h, so
the order-zero equations recover the entire obstruction. -/
theorem zero_matrix (G : Grid K 1 (2*d))
    (D : TripArc.Stars 1 (2*d) (2*h+1)) (hd : 0 < d)
    {z : Fin (2*h+1) → K} (hz : Function.Injective z)
    (F : Index 0 d h → Index 0 d h → K)
    (zero : ∀ i j u v, Pencil.Meets D (Pencil.starC i u) (Pencil.starC j v) →
      ∑ p, ∑ q, F p q * e0 p (G.w u) (z i) * e0 q (G.w v) (z j) = 0) :
    F = 0 := by
  funext p q
  exact e0_zero (a:=0) G D hd hz F zero p q p.k_le q.k_le

#print axioms zero_matrix
end
end Harborth.BasePaper.Spoke
