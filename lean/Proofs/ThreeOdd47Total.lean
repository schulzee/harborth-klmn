import ThreeOdd47Transfer
import TwoEven47Total
import AllEvenThreeAxisReduction

/-! #257 §0. The three types of crossings partition the table count,
and subtracting the two baseline products leaves precisely τ. -/
namespace Harborth.ThreeOdd47
open Finset Harborth.MainConjecture Harborth.Upper
open Harborth.TwoEven47 (hit half_hits mix split_hits tc_count merged)
open scoped Classical
noncomputable section
variable {a h n d : ℕ}
variable (B : B1 a h n)

theorem pure_count :
    ∑ p : Grid a h, ∑ q : Grid a h, hit B (.inl p) (.inl q) =
    2*((crossings B).card:ℤ) := by
  have sep : ∀ p q : Grid a h,
      Separate (n:=n) (.inl p) (.inl q) → p.1.val ≠ q.1.val := by
    intro p q h e
    exact h.1 (congrArg Sum.inl (Fin.ext e))
  rw [half_hits B _ (fun p => p.1.val) sep]
  congr 1
  unfold crossings
  conv_rhs => rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : p.1 < q.1
  · simp [hit,Separate,ends,h,h.ne,show p.1.val < q.1.val from h]
  simp [h,show ¬p.1.val < q.1.val from h]

theorem full_count : (total B:ℤ) =
    (crossings B).card + (cut B).count + mix B (ix a h) := by
  have e := split_hits B (ix a h)
  rw [pure_count B,tc_count] at e
  let s := ∑ i, ∑ j, if Separate i j ∧ B.bit i j = 1 then 1 else 0
  have h' : (s:ℤ) = ∑ i, ∑ j, hit B i j := by
    simp only [s,hit,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  change ((s/2:ℕ):ℤ) = (crossings B).card + (merged (ix a h) B).count + mix B (ix a h)
  omega

def tau (a h n : ℕ) : ℤ :=
  (a:ℤ)^2 * (((2*h+1)*n/2:ℕ):ℤ) + (h:ℤ)^2 * (((2*a+1)*n/2:ℕ):ℤ)

theorem odd_z (a : ℕ) : (z (2*a+1):ℤ) = (a:ℤ)^2 := by
  unfold z
  rw [show (2*a+1)/2=a by omega,show (2*a+1-1)/2=a by omega]
  push_cast
  ring

theorem split_H (a h n : ℕ) : (H (2*a+1) (2*h+1) n:ℤ) =
    (a:ℤ)^2*h^2 + (z (2*k a h):ℤ)*z n + tau a h n := by
  rw [show 2*k a h = (2*a+1)+(2*h+1) by unfold k; omega,z_add,H]
  push_cast
  rw [odd_z,odd_z]
  unfold tau
  push_cast
  ring

theorem gap_exact (G : B1 a h (2*d+1)) :
    gap G = excess G + outer G + mix G (ix a h) - tau a h (2*d+1) := by
  rw [gap,full_count,split_H,outer,excess]
  ring

#print axioms gap_exact
end
end Harborth.ThreeOdd47
