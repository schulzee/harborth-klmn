import ThreeOdd47MaskKernel
namespace Harborth.ThreeOdd47.Slot
open Finset
open Harborth.Even47 (weight)
open Harborth.ThreeOdd47.Mixed (low_power)
noncomputable section
variable {a b : ℕ} (C : Kernel a b)

theorem fold_add (D : Kernel a b) (f : Poly a b) :
    fold (C+D) f = fold C f + fold D f := by
  simp only [fold_apply,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

theorem fold_rev (f : Poly a b) :
    fold (fun p q => C q p) f = fold C (rev f) := by
  rw [fold_apply,fold_apply,sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [rev_at,mul_comm (wt q)]

theorem fold_flip (i j k l : ℕ) :
    fold (fun p q => C q p) (mono k l i j) = fold C (mono i j k l) := by
  rw [fold_apply,fold_apply,sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [at_mono,at_mono]
  ring

variable {i j k l : ℕ}
theorem freeX (hi : i < 2*a) (e : ∀ p p' q r, C (p,q) r = C (p',q) r) :
    fold C (mono i j k l) = 0 := by
  rw [fold_apply,sum_comm]
  apply sum_eq_zero
  intro r _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro q _
  have h := low_power (xin (a:=a) (h:=b)) (m:=i) (by simp [O]; omega)
  rw [← zero_mul (weight (y (a:=a)) q * y (a:=a) q ^ j * wt r * C (r.1,q) r * x r.1^k * y r.2^l),
    ← h,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [e p r.1,at_mono]
  simp only [wt]
  ring

theorem freeY (hj : j < 2*b) (e : ∀ p q q' r, C (p,q) r = C (p,q') r) :
    fold C (mono i j k l) = 0 := by
  rw [fold_apply,sum_comm]
  apply sum_eq_zero
  intro r _
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro p _
  have h := low_power (yin (a:=a) (h:=b)) (m:=j) (by simp [O]; omega)
  rw [← zero_mul (weight (x (h:=b)) p * x (h:=b) p ^ i * wt r * C (p,r.2) r * x r.1^k * y r.2^l),
    ← h,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [e p q r.2,at_mono]
  simp only [wt]
  ring

theorem freeS (hk : k < 2*a) (e : ∀ p p' q r, C r (p,q) = C r (p',q)) :
    fold C (mono i j k l) = 0 := by
  rw [← fold_flip]
  exact freeX _ hk e

theorem freeT (hl : l < 2*b) (e : ∀ p q q' r, C r (p,q) = C r (p,q')) :
    fold C (mono i j k l) = 0 := by
  rw [← fold_flip]
  exact freeY _ hl e

#print axioms freeS
#print axioms freeT
end
end Harborth.ThreeOdd47.Slot
