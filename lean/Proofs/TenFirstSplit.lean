import TenFirstHalf
import TenFirst
import TenSplit
import TenBoost
import TenFirstStrip
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.PoleCoefficients Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
    {P : Pairing K 9 10}
set_option maxHeartbeats 1800000

variable [CharP K 2] (D : Data K 9 10) (J : Arr K)

lemma second_row (u v y : K) :
    (∑ p, lagrangeWeight D.x p * D.x p^2 * (D.x p+y) * eval J u (D.x p) v y)
      = rowStrip J 5 u v y := by
  simp only [eval,OrderOne.Shift.val,mul_sum,rowStrip]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  have id := difference_sum D.hx y 2 e.val (by have := e.isLt;omega)
  simp only [CharTwo.sub_eq_add,show (2+e.val+2=9) = (e.val=5) by apply propext;omega] at id
  have e1 := congrArg (· * (J f g e h * u^f.val * v^g.val * y^h.val)) id
  simp only [sum_mul,ite_mul,one_mul,zero_mul] at e1
  refine Eq.trans ?_ e1
  exact sum_congr rfl fun _ _ => by ring

omit [CharP K 2] in
lemma third_col (p : ℕ) (hp : p ≤ 3) (s v y : K) :
    (∑ i, lagrangeWeight D.u i * D.u i^p * eval J (D.u i) s v y) =
      (if p=3 then 1 else 0) * colStrip J 6 s v y := by
  simp only [eval,OrderOne.Shift.val,mul_sum,colStrip]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  have z := power_sum D.hu (p+f.val) (by have := f.isLt; omega)
  trans (∑ i, lagrangeWeight D.u i * D.u i ^ (p + f.val)) *
    (J f g e h * s^e.val * v^g.val * y^h.val)
  · rw [sum_mul]
    exact sum_congr rfl fun _ _ => by rw [pow_add]; ring
  rw [z]
  have := f.isLt
  split_ifs <;> first | omega | ring1

variable (r : Row) (t : Col)
def HorizExtra (D : Data K 9 10) (r : Row) (t : Col) (J : Arr K) : Prop :=
  ∀ q l : ℕ, q ≤ 4 → l ≤ 2 →
    HH D r t (fun s v y => (s+y) * colStrip J 6 s v y * s^2 * v^q * y^l) = 0

lemma raw_split (p q l : ℕ) (hp : p ≤ 3)
    (hh : p=3 → HH D r t (fun s v y => (s+y) * colStrip J 6 s v y * s^2 * v^q * y^l) = 0) :
    raw (D.along (root r t)) p q 2 l (eval J) =
      VV D r (fun u v y => rowStrip J 5 u v y * u^p * v^q * y^l) := by
  let W : Func K := fun u s v y => (s-y)*mono p 2 q l u s v y*eval J u s v y
  change D.quad (lift D.matrix (root r t)) W = _
  have h1 : (fun s v y => ∑ i, lagrangeWeight D.u i * W (D.u i) s v y) =
      fun s v y => (s+y) * ((if p=3 then 1 else 0) * colStrip J 6 s v y) *
        s^2 * v^q * y^l := by
    funext s v y
    rw [← third_col D J p hp]
    simp only [W,mono,mul_sum,sum_mul,CharTwo.sub_eq_add]
    exact sum_congr rfl fun _ _ => by ring
  have h2 : (fun u v y => ∑ i, lagrangeWeight D.x i * W u (D.x i) v y) =
      fun u v y => rowStrip J 5 u v y * u^p * v^q * y^l := by
    funext u v y
    rw [← second_row]
    simp only [W,mono,sum_mul,CharTwo.sub_eq_add]
    exact sum_congr rfl fun _ _ => by ring
  rw [split_path,h1,h2]
  by_cases h : p=3
  · simp only [if_pos h,one_mul,hh h,zero_add]
  simp [h,HH]
end
end Harborth.EvenStage.Ten
