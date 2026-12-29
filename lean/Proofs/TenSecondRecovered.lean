import TenFirst
import TenSplit
import TenSecondDefs
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col) {J B : Arr K}
open Harborth.PoleCoefficients
variable [CharP K 2]

omit [CharP K 2] in
lemma row_power (J : Arr K) (k : ℕ) (hk : k ≤ 2) (u v y : K) :
    (∑ i, lagrangeWeight D.x i * D.x i ^ k * eval J u (D.x i) v y) = 0 := by
  simp only [eval,OrderOne.Shift.val,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun g _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun h _ => ?_
  have eq := power_sum D.hx (k+e.val) (by have := e.isLt; omega)
  rw [if_neg (by have := e.isLt; omega)] at eq
  rw [← zero_mul (J f g e h * u^f.val * v^g.val * y^h.val),← eq,sum_mul]
  exact sum_congr rfl fun _ _ => by rw [pow_add]; ring

omit [CharP K 2] in
lemma g_zero (ng : NoG J) (s v y : K) : colStrip J 6 s v y = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  split
  · next h => rw [ng i j a b h]; simp
  · rfl

lemma recoveredE (ng : NoG J) (recov : Recovered D r t J)
    (q k l : ℕ) (hq : q ≤ 5) (hk : k ≤ 1) (hl : l ≤ 4) :
    E (D.along (root r t)) J 3 q k l = 0 := by
  let W : Func K := fun u s v y => (u+v)*eval J u s v y*u^3*v^q*s^k*y^l
  have row (u v y : K) : ∑ i, lagrangeWeight D.x i * W u (D.x i) v y = 0 := by
    rw [← zero_mul ((u+v)*u^3*v^q*y^l),← row_power D J k (by omega) u v y,sum_mul]
    exact sum_congr rfl fun _ _ => by unfold W; ring
  have col (s v y : K) : ∑ i, lagrangeWeight D.u i * W (D.u i) s v y =
      colStrip J 5 s v y * s^k * v^q * y^l := by
    have h := col_five D J s v y
    rw [g_zero ng,mul_zero,add_zero] at h
    rw [← h,sum_mul,sum_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by unfold W; ring
  change D.quad (lift D.matrix (root r t)) W = 0
  rw [split_path]
  simp only [VV,row,col,mul_zero,sum_const_zero,add_zero]
  exact recov q k l hq hk hl

#print axioms recoveredE
end
end Harborth.EvenStage.Ten
