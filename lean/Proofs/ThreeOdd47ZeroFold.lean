import ThreeOdd47ZeroGoal
import ThreeOdd47TransferSupport
import ThreeOdd47Mask
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

def leftK : Kernel a b := fun p q => mask G 0 p.1 p.2 (.inl q.1)
def rightK : Kernel a b := fun p q => mask G 0 p.1 p.2 (.inr q.2)

theorem splitM (f : Poly a b) : M G f = fold (leftK G) f + fold (rightK G) f :=
  fold_add _ _ _

def cutA : Poly a b →ₗ[K a b] K a b :=
  ∑ p : O a, ∑ q : O b, ∑ s : O a, (weight x p * weight y q * weight x s *
    mask G 0 p q (.inl s)) • atPair (p,q) (s,q)

theorem cutA_test (P : Poly a b) (e g h : ℕ) :
    cutA G (P * mono e g h 0) = atA G P e g h := by
  simp only [cutA,atA,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp [atPair,mono]; ring

def cutB : Poly a b →ₗ[K a b] K a b :=
  ∑ p : O a, ∑ q : O b, ∑ s : O b, (weight x p * weight y q * weight y s *
    mask G 0 p q (.inr s)) • atPair (p,q) (p,s)

theorem cutB_test (P : Poly a b) (e g h : ℕ) :
    cutB G (P * mono e g 0 h) = atB G P e g h := by
  simp only [cutB,atB,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp [atPair,mono]; ring

theorem left_top (i j k : ℕ) :
    fold (leftK G) (mono i j k (2*b)) = cutA G (mono i j k 0) := by
  simp only [fold_apply,Fintype.sum_prod_type,cutA,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,at_mono,pow_zero,mul_one]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  
  refine sum_congr rfl fun s _ => ?_
  have w := Even47.power (yin (a:=a) (h:=b)) (2*b) (by simp [O])
  simp only [O,Fintype.card_fin,if_true] at w
  conv => rhs; rw [← mul_one (_ * _), ← w, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [wt,leftK]
  ring

#print axioms left_top

theorem right_top (i j k : ℕ) :
    fold (rightK G) (mono i j (2*a) k) = cutB G (mono i j 0 k) := by
  simp only [fold_apply,Fintype.sum_prod_type,cutB,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,at_mono,pow_zero,mul_one]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have w := Even47.power (xin (a:=a) (h:=b)) (2*a) (by simp [O])
  simp only [O,Fintype.card_fin,if_true] at w
  conv => rhs; rw [← mul_one (_ * _), ← w, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [wt,rightK]
  ring

#print axioms right_top
end
end Harborth.ThreeOdd47.Slot.Lim
