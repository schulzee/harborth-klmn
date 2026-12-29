import TenSquareRows
namespace Harborth.EvenStage.Ten.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1000000

variable (D : Data K 9 10) (J : Arr K)
lemma col (s v y : K) (k : ℕ) :
    (∑ a, lagrangeWeight D.u a * D.u a ^ k * eval J (D.u a) s v y) =
    ∑ f, ∑ g, ∑ e, ∑ h, wMoment D.u (k+f.val) *
      (J f g e h * s^e.val * v^g.val * y^h.val) := by
  simp only [eval,OrderOne.Shift.val,mul_sum]
  rw [commute]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun h _ => ?_
  rw [wMoment,sum_mul]
  exact sum_congr rfl fun a _ => by rw [pow_add]; ring

lemma col_low (s v y : K) (k : ℕ) (hk : k+1 < 4) :
    (∑ a, lagrangeWeight D.u a * D.u a ^ k * eval J (D.u a) s v y) = 0 := by
  rw [col]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ =>
    sum_eq_zero fun h _ => ?_
  rw [wMoment,power_sum D.hu _ (by omega),if_neg (by omega),zero_mul]

lemma col_top (s v y : K) :
    (∑ a, lagrangeWeight D.u a * D.u a ^ 3 * eval J (D.u a) s v y) = colStrip J 6 s v y := by
  rw [col,colStrip]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun h _ => ?_
  rw [wMoment,power_sum D.hu _ (by omega)]
  split_ifs <;> first | omega | simp

lemma col_next (s v y : K) :
    (∑ a, lagrangeWeight D.u a * D.u a ^ 4 * eval J (D.u a) s v y) =
       colStrip J 5 s v y + (∑ i, D.u i) * colStrip J 6 s v y := by
  rw [col]
  simp only [colStrip,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun h _ => ?_
  by_cases he : f.val = 6
  · rw [he,if_pos rfl,if_neg (by omega),zero_add,wMoment,moment_next D.hu (by omega)]
  rw [if_neg he,mul_zero,add_zero,wMoment,power_sum D.hu _ (by omega)]
  split_ifs <;> first | omega | simp



end
end Harborth.EvenStage.Ten.Square

