import TwoEven47BridgeRow
import TwoEven47StartEdgeBase
import TwoEven47DualReady
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

structure Input (G : B1 a b) (D : Poly a b) (U V : Tail a b) (X Y : Poly a b) : Prop where
  left : Row G (gapA a b) (capA a b) U X
  right : Row G (gapB a b) (capB a b) V Y
  cen : D + (U.r 0 + rev (V.r 0)) ∈ central a b
  bounds : D ∈ span a b (capA a b)
  gone : Vanish G D
  alt : diag D = 0
  edge : D + U.r 0 ∈ edgeSpace G
  other : rev D + V.r 0 ∈ span a b (fun _ _ s t => s<a ∧ t<b)
  test : M G (wz * D * Y) = 0

def Both (G : B1 a b) (D : Poly a b) (U V : Tail a b) (X Y : Poly a b) :=
  Input G D U V X Y ∧ Input (dual G) (swap (rev D)) (swapT V) (swapT U) (swap Y) (swap X)

end
end Harborth.TwoEven47.Inject
