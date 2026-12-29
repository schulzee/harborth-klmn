import CubicIncidenceTests
import SpokeNoPole
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Family Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K]
open Harborth.ParallelSmallOdd Pencil Coupled
variable {h m n : ℕ} {D : TripArc.Stars 11 8 (2*h+1)}
    {F : PolyMat (Base 5 4 h) 5 4 h}

/-- §6, from the terminal equations and the nonzero scalar to (collapseH). -/
theorem collapse (data : Spoke.Data (grid 5 4 h) D F m n 3)
    (t : Fin 8) (b : Base 5 4 h) (hb : b ≠ 0)
    (scalar : ∀ r x y, x ≠ 0 → x+y ≠ 0 → highest (U F n) 3 r x y =
      (∏ j, (r + (grid 5 4 h).t j)) * (r+y) * b) :
    ∃ η, Collapse (evenData D (grid 5 4 h).s (grid 5 4 h).t
      (grid 5 4 h).hs (grid 5 4 h).ht) t η := by
  let := charTwo 11 8 (2*h+1)
  have ind : AlgebraicIndependent (ZMod 2) (grid 5 4 h).s :=
    (generic_indep 11 8 (2*h+1)).comp Sum.inl Sum.inl_injective
  exact incidence_collapse _ _ D (generic 11 8 (2*h+1)).nt b hb scalar ind data.full t

#print axioms collapse
end
end Harborth.BasePaper.Spoke.Cubic
