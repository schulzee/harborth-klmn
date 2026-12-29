import TenColumnBase
import TenFirstPad
import PoleCoefficientsTwo

/-! K567 §11. Once the fifth row strip vanishes, the enlarged support
satisfies the hypotheses of the order-two column descent. -/
namespace Harborth.EvenStage.Ten
open Harborth.PoleCoefficients Harborth.Paper1 Harborth.Paper2 Harborth.BasePaper.Spoke Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J : Arr K}

lemma eval_zero_arr (G : Data K 9 10) (h : eval J = 0) : J = 0 := by
  funext i j k l
  apply Extract.both G.hx (show 6 ≤ 9 by decide) (A:=J i j) _ k l
  intro p q
  refine Extract.both G.hu (show 7 ≤ 10 by decide)
    (A:=fun f g => Extract.at2 (J f g) (G.x p) (G.x q)) ?_ i j
  intro a b
  rw [← Extract.rows,← eval_extract,h]
  rfl

def RowLow (J : Arr K) : Prop := ∀ i j k l, J i j k l ≠ 0 → k.val ≤ 4

lemma strip_row_low (G : Data K 9 10) (h : ∀ u v y, rowStrip J 5 u v y = 0) : RowLow J := by
  let B : Arr K := fun i j k l => if k.val = 5 then J i j k l else 0
  have z : B = 0 := by
    apply eval_zero_arr G
    funext u s v y
    change eval B u s v y = 0
    trans s^5 * rowStrip J 5 u v y
    · simp only [eval,OrderOne.Shift.val,B,rowStrip,mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      by_cases a : k.val = 5
      · simp [a]; ring
      · simp [a]
    rw [h,mul_zero]
  intro i j k l ne
  by_contra bad
  have t : k.val = 5 := by have := k.isLt; unfold OrderOne.Shift.I at k; omega
  exact ne (by simpa only [B,if_pos t,Pi.zero_apply] using congrFun (congrFun (congrFun (congrFun z i) j) k) l)

lemma strip_col_low (G : Data K 9 10) (h : colStrip J 5 = 0) :
    ∀ i j k l, i.val = 5 → J i j k l = 0 := by
  let B : Arr K := fun i j k l => if i.val = 5 then J i j k l else 0
  have z : B = 0 := by
    apply eval_zero_arr G
    funext u s v y
    change eval B u s v y = 0
    trans u^5 * colStrip J 5 s v y
    · simp only [eval,OrderOne.Shift.val,B,colStrip,mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      by_cases a : i.val = 5
      · simp [a]; ring
      · simp [a]
    simp [h]
  intro i j k l hi
  simpa only [B,if_pos hi,Pi.zero_apply] using congrFun (congrFun (congrFun (congrFun z i) j) k) l
lemma Fits.low_alt (F : Fits D J) (low : RowLow J) :
    eval J ∈ Alternating 4 5 2 0 := by
  apply F.basic.pairs
  intro i j k l ne
  have c := F.cap i j k l ne
  have hk := low i j k l ne
  have hl := low j i l k (by rwa [F.alt.1 j i l k])
  apply Submodule.subset_span
  refine ⟨_,_,_,_,?_,rfl⟩
  unfold Allowed PoleCoefficients.Fits
  unfold Cap at c
  unfold OrderOne.Shift.I at i j
  omega

lemma Fits.low_box (F : Fits D J) (low : RowLow J) :
    eval J ∈ PoleCoefficients.Box 4 6 := by
  apply F.basic.pairs
  intro i j k l ne
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨_,_,_,_,Nat.le_of_lt_succ i.isLt,low i j k l ne,rfl⟩
  · exact Submodule.subset_span ⟨_,_,_,_,Nat.le_of_lt_succ j.isLt,
      low j i l k (by rwa [F.alt.1 j i l k]),rfl⟩


section
variable [CharP K 2]
lemma Fits.low_tiers (F : Fits D J) : Tiers (a:=4) (d:=5) D 2 (eval J) := by
  intro c hc p q k l a b e h
  refine Eq.trans ?_ (F.keys c hc p q k l a b e h)
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply']
  congr 1
  funext u s v y
  simp only [Pi.mul_apply,mono,CharTwo.sub_eq_add]
  ring

lemma Fits.low_tests (F : Fits D J) (low : RowLow J)
    {P : Pairing K 9 10} (hp : Path P) (hl : D.lift = lift D.matrix P) :
    Tests (a:=4) (d:=5) D (eval J) 4 := by
  intro p q k l hpd hq hk he
  induction p generalizing q with
  | zero => exact raw_small D hp hl (F.low_box low) (by omega) (by omega)
  | succ p ih =>
    by_cases hc : p+1+6+2 ≤ 10
    · exact raw_small D hp hl (F.low_box low) hc (by omega)
    have hz := shift D (eval J) p q k l
    rw [F.low_tiers (5-(p+1)) (by omega) p q k l (by omega) (by omega)
      (by omega) (by omega), ih (q+1) (by omega) (by omega), sub_zero] at hz
    exact hz


end

theorem Fits.zero_of_H {D : Data (Joint 9 10) 9 10} {r : Row} {t : Col} {J : Arr (Joint 9 10)}
    (fit : Fits (D.along (root r t)) J) (hx : D.x = rows 9 10) (hu : D.u = cols 9 10)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (h : ∀ u v y, rowStrip J 5 u v y = 0) : J = 0 := by
  let _ := charP_genField_zmod2 (9+10)
  let G := D.along (root r t)
  have low := strip_row_low D h
  obtain ⟨φ,e⟩ := rows_map 9 10
  have gx : G.x = rows 9 10 := hx
  apply eval_zero_arr D
  exact translated_zero (a:=4) (d:=5) G (columnTour (a:=4) (d:=5) G adj)
    (by decide) (by decide) φ (gx.trans e.symm)
    (axes_of_generic (a:=4) (d:=5) G hx hu) (gx.symm ▸ rows_independent 9 10)
    (order_column (a:=4) (d:=5) G adj) ho adj (path_root r t) rfl (D.root_binary r t)
    (fit.low_alt low) fit.cross fit.low_tiers (fit.low_tests low (path_root r t) rfl)

#print axioms Fits.zero_of_H
end
end Harborth.EvenStage.Ten
