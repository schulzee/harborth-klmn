import EightSquareSplit
import EightColumn
import EightMoments
import EvenStageBridge

/-! K567 §9, the final square after the tournament switches.
Transport all eight moments to columns of degree at most one, and
lift the remaining highest tests with the polynomial of exceptional
targets. The final ordered derivatives isolate the other columns. -/
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m : ℕ}
set_option maxHeartbeats 1700000

theorem final_square (D : Data K (2*m+1) 8) (J : Arr K m) (hm : 4 ≤ m)
    (r : Fin (2*m+1)) (t : Fin 8) (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (fit : Fits (D.along (root r t)) J) (corr : Corrected D r (primary J)) :
    primary J = 0 := by
  let E := D.along (root r t)
  obtain ⟨T,ht,ga⟩ := corr.gaugeAt
  have em := Fits.emom D J hm r t fit
  have tr := fit.col_trace ind ho adj (path_root r t) rfl (D.root_binary r t)
  have first := fun i => fit.quotient (D.u i)
  unfold Tri.Quot at first
  choose F sym bd wd fac using first
  have second := Square.quotient E J r t rfl fit adj tr F fac hm T ht ga em ind sym bd wd
  unfold Tri.Quot at second
  choose! Q sq bq wq div using second
  apply weighted_primary E J hm fit adj ind T ht Q
  · intro i hi
    refine ⟨sq i hi,bq i hi,wq i hi,fun s y => ?_⟩
    refine (fac i s y).trans ?_
    rw [div i hi]; ring
  · exact Square.weighted E J r t rfl fit adj tr F fac hm T ht ga em ind Q wq div

#print axioms final_square
end
end Harborth.EvenStage.Eight
