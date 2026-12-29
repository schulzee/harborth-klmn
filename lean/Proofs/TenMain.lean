import TenReduction
import TenCaseI
import TenCaseII
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]
open Polynomial
set_option maxHeartbeats 1600000

open Harborth.Paper2 Harborth.BasePaper.Spoke
theorem ten
    (D : Data K₀ 9 10) (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing K₀ 9 10} (hp : Path P) : (D.along P).space 4 5 2 1 = ⊥ :=
  via_cases caseI_zero caseII_zero D hx hu ho adj hp

#print axioms ten
theorem grid_zero {h : ℕ}
    (D : Data (Base 4 5 h) 9 10)
    (hx : D.x = (grid 4 5 h).s) (hu : D.u = (grid 4 5 h).t)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing (Base 4 5 h) 9 10} (hp : Path P) :
    (D.along P).space 4 5 2 1 = ⊥ :=
  grid_via_cases caseI_zero caseII_zero D hx hu ho adj hp

#print axioms grid_zero
end
end Harborth.EvenStage.Ten
