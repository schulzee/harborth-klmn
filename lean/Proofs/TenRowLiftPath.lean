import TenSecondTrace
import TenSecondRecovered
import SevenDivideDeriv
namespace Harborth.EvenStage.Ten.RowLift
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) {J : Arr K}
set_option maxHeartbeats 1200000

lemma col_power (ng : NoG J) (s v y : K) (p : ℕ) (hp : p ≤ 4) :
    (∑ i, lagrangeWeight D.u i * D.u i ^ p * eval J (D.u i) s v y) =
    (if p = 4 then 1 else 0) * colStrip J 5 s v y := by
  simp only [eval,OrderOne.Shift.val,colStrip,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [ite_mul,one_mul,zero_mul]
  by_cases hf : f.val = 6
  · simp [ng _ _ _ _ hf,hf]
  have pw := power_sum D.hu (p+f.val) (by have := f.isLt; omega)
  simp only [show (p+f.val+1=10) = (p=4 ∧ f.val=5) by apply propext; have := f.isLt; omega] at pw
  have t := congrArg (· * (J f g e a*s^e.val*v^g.val*y^a.val)) pw
  simp only [sum_mul,ite_mul,one_mul,zero_mul,ite_and] at t
  refine Eq.trans ?_ t
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring

variable [CharP K 2] (r : Row) (t : Col)
lemma basis_path (ng : NoG J) (q k l : ℕ) (hq : q ≤ 3) (hk : k ≤ 2) :
    D.quad (lift D.matrix (root r t)) (pairTerm J 4 q k l) =
      HH D r t (fun s v y => colStrip J 5 s v y*s^k*v^q*y^l) := by
  have vert (u v y : K) : ∑ i, lagrangeWeight D.x i * pairTerm J 4 q k l u (D.x i) v y = 0 := by
    rw [← zero_mul (y^l*(u^4*v^q+u^q*v^4)),← row_power D J k hk u v y,sum_mul]
    exact sum_congr rfl fun i _ => by unfold pairTerm; ring
  have hor (s v y : K) : ∑ i, lagrangeWeight D.u i * pairTerm J 4 q k l (D.u i) s v y =
      colStrip J 5 s v y*s^k*v^q*y^l := by
    have a := col_power D ng s v y 4 le_rfl
    have b := col_power D ng s v y q (by omega)
    rw [if_pos rfl,one_mul] at a
    rw [if_neg (by omega),zero_mul] at b
    rw [← a,← add_zero ((_ * _ * _ * _ : K)),← zero_mul (s^k*v^4*y^l),← b]
    simp only [sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold pairTerm; ring
  rw [split_path]
  simp only [vert,hor,VV,mul_zero,sum_const_zero,add_zero]

end
end Harborth.EvenStage.Ten.RowLift
