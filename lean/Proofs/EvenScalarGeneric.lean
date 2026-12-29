import EvenScalarSpace
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Module
noncomputable section
variable {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
variable (D : Data (Joint (2*a) (2*d)) (2*a) (2*d))
variable (hx : D.x = rows _ _) (hu : D.u = cols _ _)

include hx hu in
theorem independent : (grid D ha hd).Independent := by
  intro v w
  obtain ⟨A,h⟩ := generic_velocity (n:=2*a+2*d) (Fin.addCases v w)
  simp only [grid,hx,hu]
  exact ⟨A,fun j => by simp [rows,h],fun j => by simp [cols,h]⟩

include hu in
theorem independent_cols : (grid D ha hd).IndependentCols := by
  obtain ⟨ι,h⟩ := cols_map (2*a) (2*d)
  exact ⟨ι,h.trans hu.symm⟩

include ha in
theorem infinite_joint : Infinite (Joint (2*a) (2*d)) := by
  have : Nonempty (Fin (2*a+2*d)) := ⟨⟨0,by omega⟩⟩
  exact Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (Fin (2*a+2*d)) (ZMod 2)) (Joint (2*a) (2*d)))

variable {D} (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
variable (r : Fin (2*a)) (t : Fin (2*d))
local instance jointChar (m n : ℕ) : CharP (Joint m n) 2 := charP_genField_zmod2 (m+n)
include ho adj hx hu
theorem theorem_one {J : EvenScalar.Coeff (Joint (2*a) (2*d))} (sol : Solution D r t J) :
    (grid D ha hd).X (OrderOne.Pmask D r t) J = 0 ↔ J = 0 := by
  have := infinite_joint (d := d) ha
  exact sol.detect ha hd ho adj (independent ha hd D hx hu) (independent_cols ha hd D hu)

def transfer (ha : 3 ≤ a) (hd : 3 ≤ d) (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (r : Fin (2*a)) (t : Fin (2*d)) :
    (grid D ha hd).Transfer (OrderOne.Pmask D r t) (OrderOne.Vmask D r) (D.tournaments adj)
      (finrank (Joint (2*a) (2*d)) (space D r t)) where
  W := space D r t
  dimension := le_rfl
  terms J _ := iterate J
  start _ _ := rfl
  stages J h := by
    have := infinite_joint (d := d) ha
    exact Solution.inputs ha hd ho adj (independent ha hd D hx hu) (independent_cols ha hd D hu) h

include ha hd
theorem theorem_eight :
    Function.Injective ((extract a d).comp (space D r t).subtype) := by
  have := infinite_joint (d := d) ha
  let G := grid D ha hd
  let φ := OrderOne.Pmask D r t
  have ind := independent ha hd D hx hu
  let V := (transfer ha hd hx hu ho adj r t).family ha hd ind (bits D r t)
  exact G.injective φ ha hd (G.reduction φ ha ind (bits D r t)
    (V.translated ha hd ind (bits D r t)))

theorem dimension_one_axis :
    finrank (Joint (2*a) (2*d)) (space D r t) ≤ b a d := by
  have := infinite_joint (d := d) ha
  exact (transfer ha hd hx hu ho adj r t).bound ha hd (independent ha hd D hx hu) (bits D r t)

#print axioms theorem_one
#print axioms theorem_eight
#print axioms dimension_one_axis
end
end Harborth.EvenScalar.Grid
