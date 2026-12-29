import FiveConvexDeltaDefs
import ResidueDoubleBasics
namespace Harborth.BasePaper.Spoke.FiveConvex
open Harborth.ParallelSmallOdd Pencil Coupled NoPole Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {a d h n : ℕ}
set_option maxHeartbeats 3000000

open Harborth.ResidueDouble
abbrev Layers (K : Type) := ℕ → ℕ → K → K → K

def V (F : Layers K) (x u y v : K) :=
  ∑ i : Fin 4, ∑ j : Fin 4, F i.val j.val x y * u^i.val * v^j.val

structure LayerData (F : Layers K) (d : ℕ) : Prop where
  ne : F ≠ 0
  sym : ∀ i j x y, F i j x y = F j i y x
  vanish : ∀ i j, 3 < i+j → F i j = 0
  deg : ∀ i j y, Deg (min d (d+1-j)) (fun x => F i j x y)
  top : ∀ y, Deg (d-2) (fun x => F 3 0 x y)
  diag : ∀ i j, Deg (2*d-1) (fun x => F i j x x)
end
end Harborth.BasePaper.Spoke.FiveConvex
