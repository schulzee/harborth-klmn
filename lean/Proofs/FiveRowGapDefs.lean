import SpokeNoPole

namespace Harborth.BasePaper.Spoke.Five
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Finset
noncomputable section
variable {K : Type} [Field K] {d h : ℕ}

structure Gap (G : Grid K 5 (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars 5 (2*d) (2*h+1)) (E : Fin h → K → K → K) : Prop where
  left : ∀ k x, Deg (d-4) (fun r => E k r x)
  right : ∀ k r, Deg (d-3) (E k r)
  zero : ∀ i j l s, i ≠ j → Pencil.Meets D (Pencil.starC l (.inr i)) (.inl (s,j)) →
    ∑ k, z l ^ k.val * E k (G.t i) (G.t j) = 0

def roots (G : Grid K 5 (2*d)) (r : K) := ∏ i, (r + G.s i)
end
end Harborth.BasePaper.Spoke.Five
