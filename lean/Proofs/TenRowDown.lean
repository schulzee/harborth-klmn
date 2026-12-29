import TenRowDownShift
import TenColumn

/-! K567 §12. When the two highest column strips vanish, repeated
division by the row difference ends with an array independent of the
row variables. Its common-row values then determine the whole array. -/
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
set_option maxHeartbeats 2000000

namespace Down
variable {K : Type} [Field K] {D : Data K 9 10} {r : Row} {t : Col}

lemma constant_zero {J : Arr K} (nar : Narrow 0 J) (z : ZeroRows D J) : J = 0 := by
  apply eval_zero_arr D
  funext u s v y
  change eval J u s v y = 0
  rw [← z 0 u v]
  unfold eval OrderOne.Shift.val
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases h : J i j k l = 0
  · simp [h]
  obtain ⟨_,_,a,b⟩ := nar i j k l h
  simp [Nat.eq_zero_of_le_zero a,Nat.eq_zero_of_le_zero b]

theorem run [Infinite K] [CharP K 2] (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Arr K} {n : ℕ} (hn : n ≤ 5) (nar : Narrow n J)
    (b : Basic (D.along (root r t)) J) (key : Key (D.along (root r t)) J)
    (sm : Small (D.along (root r t)) J) : J = 0 := by
  induction n generalizing J
  all_goals
    have tr := b.row_trace ind ho adj (path_root r t) rfl (D.root_binary r t) key
    have zero : ZeroRows D J := by
      apply local_zero (d:=5) (D.along (root r t)) adj ind (by decide) (eval J)
        (fun i => traces b.alt.1 nar _) (basic_alt b) tr
      intro p q k l hp hq hk hl
      exact sm p q k l (by omega) (by omega) hk hl
  case zero => exact constant_zero nar zero
  case succ n ih =>
      obtain ⟨B,div,cap,narrow,sy⟩ := divide_step b nar zero
      have test := firstTests D r t tr zero nar sm
      have nxt := basic_next (D:=D.along (root r t)) ho adj (path_root r t) rfl ind b div sy cap narrow test
      have z := ih (by omega) narrow nxt (second_key _ cap div test)
        (small_step D r t narrow (by omega) div sm)
      apply eval_zero_arr D
      funext u s v y
      rw [div u s v y,z]
      simp [eval,OrderOne.Shift.val]

end Down

theorem Fits.zero_of_GD {D : Data (Joint 9 10) 9 10} {r : Row} {t : Col} {J : Arr (Joint 9 10)}
    (fit : Fits (D.along (root r t)) J) (hx : D.x = rows 9 10) (hu : D.u = cols 9 10)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (_fin : Final J) (g : NoG J) (d : colStrip J 5 = 0) : J = 0 := by
  let _ := charP_genField_zmod2 (9+10)
  have : Infinite (Joint 9 10) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (Fin (9+10)) (ZMod 2)) (Joint 9 10))
  have ind : D.JointIndependent := by
    intro v w
    obtain ⟨δ,h⟩ := generic_velocity (n:=9+10) (Fin.addCases v w)
    exact ⟨δ,fun i => by simp [hx,rows,h],fun i => by simp [hu,cols,h]⟩
  have low (i j k l) (ne : J i j k l ≠ 0) : i.val ≤ 4 := by
    have a := mt (strip_col_low D d i j k l) ne
    have b := mt (g i j k l) ne
    have := i.isLt
    omega
  have nar : Down.Narrow 5 J := by
    intro i j k l ne
    exact ⟨low i j k l ne,low j i l k (by rwa [fit.alt.1 j i l k]),
      Nat.le_of_lt_succ k.isLt,Nat.le_of_lt_succ l.isLt⟩
  exact Down.run ind ho adj le_rfl nar fit.basic fit.key (Down.small_first D r t fit nar)

#print axioms Fits.zero_of_GD
end
end Harborth.EvenStage.Ten
