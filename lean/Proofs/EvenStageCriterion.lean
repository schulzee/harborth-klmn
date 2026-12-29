import EvenStageLocalProof
import EvenScalarOriginal

/-! Card 202, Theorem C for an old root. Both versions use the original
coefficient space, arbitrary admissible paths, and the joint field. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
variable {D : Data (Joint (2*a) (2*d)) (2*a) (2*d)}
variable (hx : D.x = rows _ _) (hu : D.u = cols _ _)
variable (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
variable {P : Pairing (Joint (2*a) (2*d)) (2*a) (2*d)} (hp : Path P)
local instance origTwo (m n : ℕ) : CharP (Joint m n) 2 := charP_genField_zmod2 (m+n)
include ha hd hx hu ho adj hp

theorem theorem_C_row (r : Fin (2*a)) (R : RowOrders (OrderOne.Vmask D r)) :
    (D.along P).space a d 2 0 = ⊥ := by
  let t : Fin (2*d) := ⟨0,by omega⟩
  let _ := infinite_joint (d:=d) ha
  apply (compare_original ha hd hx hu r t).zero ho hp
  apply eq_bot_iff.mpr
  intro J hJ
  exact Solution.ordered ha hd ho adj (independent ha hd D hx hu)
    (independent_cols ha hd D hu) (show Solution D r t J from hJ) R

theorem theorem_C_col (t : Fin (2*d)) (R : RowOrders (OrderOne.Vmask D.transpose t)) :
    (D.along P).space a d 2 0 = ⊥ := by
  let r : Fin (2*a) := ⟨0,by omega⟩
  let _ := infinite_joint (d:=d) ha
  apply Comparison.bot_swap ho hp (compare_dual ha hd hx hu r t)
  apply eq_bot_iff.mpr
  intro J hJ
  exact Solution.ordered hd ha (orth_dual ho) (adj_dual adj) (independent_dual ha hd D hx hu)
    (cols_dual ha hd D hx) (show Solution D.transpose t r J from hJ) R

#print axioms theorem_C_row
#print axioms theorem_C_col
end
end Harborth.EvenScalar.Grid
