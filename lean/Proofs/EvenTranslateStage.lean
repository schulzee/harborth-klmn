import EvenTranslateTests
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}
variable {a d : ℕ} (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))
abbrev Box (K : Type) (a d : ℕ) := Array4 K (d+1) (a+1)
abbrev Mask (a d : ℕ) := I (d+1) → I (d+1) → I (a+1) → I (a+1) → Prop

def Tests (F : Func K) :=
  Crossed D F ∧ ∀ c₀, c₀ ≤ 2 → ∀ r t k l : ℕ, r+c₀ < d → t < d+c₀ →
    k+c₀ < a → l < a+c₀ → keySum D b c F r t k l = 0

def Fits (M : Mask a d) (A : Box K a d) :=
  (∀ i j k l, A i j k l ≠ 0 → M i j k l) ∧ Alt4 A ∧
    Tests D b c (fun u s v y => val A u v s y)

def stage (M : Mask a d) : Submodule K (Box K a d) where
  carrier := {A | Fits D b c M A}
  zero_mem' := by simp [Fits,Alt4,Tests,Crossed,keySum,val]
  add_mem' := by
    intro A B h g
    change Fits D b c M A at h
    change Fits D b c M B at g
    have add (x y z w : K) : val (A+B) x y z w = val A x y z w + val B x y z w := by
      simp only [val,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
    · intro i j k l nz
      by_cases e : A i j k l = 0
      · exact g.1 _ _ _ _ (by simpa [e] using nz)
      exact h.1 _ _ _ _ e
    · intro i j k l; simp only [Pi.add_apply]; rw [h.2.1.1,g.2.1.1]
    · intro i k; simp [h.2.1.2,g.2.1.2]
    · intro p i q j x y z
      simp only [add,h.2.2.1 p i q j x y z,g.2.2.1 p i q j x y z,add_zero]
    intro m hm r t k l hr ht hk hl
    simpa only [keySum,add,mul_add,Finset.sum_add_distrib,add_zero] using
      congrArg₂ (· + ·) (h.2.2.2 m hm r t k l hr ht hk hl) (g.2.2.2 m hm r t k l hr ht hk hl)
  smul_mem' := by
    intro x A h
    change Fits D b c M A at h
    have mul (p q r s : K) : val (x • A) p q r s = x * val A p q r s := by
      simp only [val,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
    · intro i j k l nz
      exact h.1 _ _ _ _ (right_ne_zero_of_mul (show x * A i j k l ≠ 0 from nz))
    · intro i j k l; simp only [Pi.smul_apply]; rw [h.2.1.1]
    · intro i k; simp [h.2.1.2]
    · intro p i q j z u v; simp only [mul,h.2.2.1 p i q j z u v,mul_zero]
    intro m hm r t k l hr ht hk hl
    have e := congrArg (x * ·) (h.2.2.2 m hm r t k l hr ht hk hl)
    simp only [keySum,Finset.mul_sum,mul_zero] at e
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
    simp only [mul]; rw [mul_left_comm]

end
end Harborth.EvenStage.OrderOne.Shift
