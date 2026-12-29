import TenDefs
import PoleCoefficientsMoments

/-! Ten columns §10. Top two first-slot moments and the horizontal path. -/
namespace Harborth.EvenStage.Ten
open Finset OrderOne.Shift Harborth.Paper1
noncomputable section
variable {K : Type} [Field K]

open Harborth.PoleCoefficients
variable [CharP K 2] (D : Data K 9 10) (J : Arr K)
set_option maxHeartbeats 1300000

lemma row_zero (a : ℕ) (ha : a ≤ 1) (u v y : K) :
    (∑ i, lagrangeWeight D.x i * D.x i^a * (D.x i+y) * eval J u (D.x i) v y) = 0 := by
  simp only [eval,OrderOne.Shift.val,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun g _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun h _ => ?_
  have eq := difference_sum D.hx y a e.val (by have := e.isLt;omega)
  simp only [if_neg (show a+e.val+2 ≠ 9 by have := e.isLt;omega),CharTwo.sub_eq_add] at eq
  rw [← zero_mul (J f g e h * u^f.val * v^g.val * y^h.val),← eq,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma col_six (s v y : K) :
    (∑ a, lagrangeWeight D.u a * D.u a^2 * (D.u a+v) * eval J (D.u a) s v y)
      = colStrip J 6 s v y := by
  simp only [eval,OrderOne.Shift.val,mul_sum,colStrip]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  have id := difference_sum D.hu v 2 f.val (by have := f.isLt;omega)
  simp only [CharTwo.sub_eq_add,show (2+f.val+2=10) = (f.val=6) by apply propext;omega] at id
  have e1 := congrArg (· * (J f g e h * s^e.val * v^g.val * y^h.val)) id
  simp only [sum_mul,ite_mul,one_mul,zero_mul] at e1
  refine Eq.trans ?_ e1
  exact sum_congr rfl fun _ _ => by ring


def tau10 := ∑ i, lagrangeWeight D.u i * D.u i ^ 10

lemma next_power (f : I 6) (v : K) :
    (∑ i, lagrangeWeight D.u i * D.u i^3 * (D.u i+v) * D.u i^f.val) =
      (if f.val = 5 then 1 else 0) + (tau10 D+v) * (if f.val = 6 then 1 else 0) := by
  by_cases h : f.val = 6
  · simp only [h,if_true,show (6:ℕ) ≠ 5 by decide,if_false,mul_one,zero_add]
    have t := power_sum D.hu 9 (by decide)
    rw [if_pos (by decide)] at t
    trans tau10 D + v * (∑ i, lagrangeWeight D.u i * D.u i^9)
    · rw [tau10,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [t,mul_one]
  have t := difference_sum D.hu v 3 f.val (by have := f.isLt;omega)
  rw [if_neg h,mul_zero,add_zero]
  simpa only [CharTwo.sub_eq_add,show (3+f.val+2=10) = (f.val=5) by apply propext;omega] using t

lemma col_five (s v y : K) :
    (∑ i, lagrangeWeight D.u i * D.u i^3 * (D.u i+v) * eval J (D.u i) s v y)
      = colStrip J 5 s v y + (tau10 D+v) * colStrip J 6 s v y := by
  simp only [eval,OrderOne.Shift.val,mul_sum,colStrip,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  trans (∑ i, lagrangeWeight D.u i * D.u i^3 * (D.u i+v) * D.u i^f.val) *
    (J f g e h * s^e.val * v^g.val * y^h.val)
  · rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  rw [next_power]
  split_ifs <;> ring

end
end Harborth.EvenStage.Ten
