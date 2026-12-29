import TenRowIdentity
import TenSecondBasic
import TenGauge
import TenIndep
import TenRowDown
import TenDivide

/-! Case II of the ten-column argument. The first weighted lift uses the
quadratic auxiliary solution. The second uses the quotient strip itself. -/
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
set_option maxHeartbeats 2000000

theorem caseII_zero (D : Data (Harborth.EvenStage.Joint 9 10) 9 10) (r : Row) (t : Col)
    (hx : D.x = rows _ _) (hu : D.u = cols _ _) (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (J : Arr (Harborth.EvenStage.Joint 9 10)) (fit : Fits (D.along (root r t)) J)
    (fin : Final J) (ii : CaseII D r t J) : J = 0 := by
  let _ := charP_genField_zmod2 (9+10)
  let _ : Infinite (Harborth.EvenStage.Joint 9 10) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (Fin (9+10)) (ZMod 2)) (Harborth.EvenStage.Joint 9 10))
  have ind : D.JointIndependent := by
    intro v w
    obtain ⟨δ,h⟩ := generic_velocity (n:=9+10) (Fin.addCases v w)
    exact ⟨δ,fun i => by simp [hx,rows,h],fun i => by simp [hu,cols,h]⟩
  let E := D.along (root r t)
  have tr := fit.row_trace ind ho adj (path_root r t) rfl (D.root_binary r t)
  obtain ⟨ix,L,xf,ui⟩ := independent D hx hu
  obtain ⟨P,eq,aux⟩ := ii.2
  obtain ⟨T,ht,d,c,b,ga⟩ := gauge D r t P ix L xf ui aux
  have hz := xzero D r t fit fin P T ht d c b ga
  obtain ⟨rows0,z⟩ := RowLift.first_zero D r t adj ind ii.1 tr fit fin P eq T ht hz
  obtain ⟨recov,U,u⟩ := recover D r t ind fit fin ii z
    (RowLift.recover_base D r t adj ii.1 tr rows0)
  obtain ⟨B,div,cap,sy⟩ := divide fit ii.1 rows0
  obtain ⟨test,key,lo⟩ := second_tests D r t fit ii.1 tr rows0 recov cap div
  have basic := Second.basic (D:=E) ho adj (path_root r t) rfl ind fit div sy cap test
  have tr' := basic.row_trace ind ho adj (path_root r t) rfl (D.root_binary r t) key
  have ng : NoG B := by
    intro i j k l hi
    by_contra ne
    have := (cap i j k l ne).1
    omega
  have strip := div.strip u
  have rows1 := RowLift.second_vanish D r t adj ind ng tr' basic lo U strip
  have vanish := second_zero D div strip rows1
  exact fit.zero_of_GD hx hu ho adj fin ii.1 vanish.2

#print axioms caseII_zero
end
end Harborth.EvenStage.Ten
