import CubicAssemble
import CubicMoment
import CubicValuation

/-! K567 §6, exclusion of a cubic obstruction on the eleven-by-eight grid. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Coupled Pencil Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {h m n : ℕ}
set_option maxHeartbeats 1600000
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage

theorem exclusion (h : ℕ) : ¬ Witness 5 4 h 3 := by
  let := Pencil.charTwo 11 8 (2*h+1)
  let := Pencil.infinite (l:=11) (m:=8) (n:=2*h+1) (by decide)
  let := charP_genField_zmod2 (8+(2*h+1))
  intro W
  obtain ⟨E,C,J,w,η,hx,hu,r⟩ := prepare W
  obtain ⟨alg,fr,x,u⟩ := grid_fraction h
  obtain ⟨ext,fr',zero,succ,cols⟩ := grid_tower (Ground h) (Base 5 4 h)
  have sx := hx.trans x
  have su := hu.trans u
  obtain ⟨k,ρ,sym,cap,lead,fac,low,high⟩ := ten E 0 0 η C r.adj r.cols r.col r.mem.2 r.trace r.high
  refine finish (Ground h) r sx su (labels_independent h) k fac ?_
  intro allmom kmom
  have kill := valuation (Ground h) (Rest (Ground h)) (Base 5 4 h)
    E.hx ((congrFun sx 0).trans zero) (fun i => (congrFun sx i.succ).trans (succ i))
    (labels_injective h) (labels_independent h) (v:=E.u)
    (fun i => (congrFun su i).trans (cols (labels h i)))
    (correctedTour r) k w ρ sym cap lead low high allmom kmom
  exact kill.2

#print axioms exclusion
end
end Harborth.BasePaper.Spoke.Cubic
