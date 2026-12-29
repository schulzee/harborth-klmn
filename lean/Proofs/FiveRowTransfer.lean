import FiveRowGapDefs
import ParallelSmallOddSeries
import PencilProbe
/-! §7. Vertical-weighted pairings and the common product moments. -/
namespace Harborth.BasePaper.Spoke.Five
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Finset Pencil
noncomputable section
variable {K : Type} [Field K] {d h : ℕ}
  (G : Grid K 5 (2*d)) (z : Fin (2*h+1) → K)
  (D : TripArc.Stars 5 (2*d) (2*h+1)) (E : Fin h → K → K → K)

def L (s v : Fin 5) (H : K → K → K) :=
  ∑ i, ∑ j, (den G.t i)⁻¹ * (den G.t j)⁻¹ * H (G.t i) (G.t j) * D.matrix K (.inl (s,i)) (.inl (v,j))

def common (e : K → K → K) (s : Fin 5) (i j : ℕ) :=
  L G D s s (fun x y => (x+y) * (e x y * e y x) * x^i * y^j)

end
end Harborth.BasePaper.Spoke.Five
