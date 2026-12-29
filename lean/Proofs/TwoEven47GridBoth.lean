import TwoEven47GridCol
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {D : B1 a d} {v : Small a d j} {h : ℕ}

theorem col_below (hv : v ∈ limA D j) (hh : h+1 < a) :
    col h (X a d j v) = 0 := by
  funext q p t r
  rw [col_X hv (by omega)]
  simp [hh.ne]

theorem col_both (hv : v ∈ limA D j) (ha : 0 < a) :
    col (a-1) (X a d j v + Y a d j v) = eta a d * wide v := by
  have add : ∀ J L : Slot a d, col (a-1) (J+L) = col (a-1) J + col (a-1) L := by
    intro J L; funext q p t r; simp only [col,mul_add,Pi.add_apply,sum_add_distrib]
  rw [add]
  funext q p t r
  simp only [Pi.add_apply]
  rw [col_X hv (by omega),col_Y v ha,← sum_add_distrib]
  simp only [Pi.mul_apply,eta,wide,Finset.sum_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i.2.2.val a with hi|hi|hi
  · simp [hi.ne,not_le.mpr hi,not_lt.mpr hi.le]
  · simp [hi,show a-1+1=a by omega,term,mono];ring
  simp [hi,hi.le,hi.ne',term,mono];ring

theorem row_both (hv : v ∈ limA D j) (hh : h < d) :
    row h (X a d j v + Y a d j v) = if h+1=d then lead v else 0 := by
  have add : ∀ J L : Slot a d, row h (J+L) = row h J + row h L := by
    intro J L; funext q p t r; simp only [row,mul_add,Pi.add_apply,sum_add_distrib]
  rw [add,row_Y v hh,add_zero,row_X hv hh]

#print axioms col_both
#print axioms row_both
end
end Harborth.TwoEven47.Special
