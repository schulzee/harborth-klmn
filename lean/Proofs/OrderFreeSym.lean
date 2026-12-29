import OrderFreeKeys

/-! Direct proof of key symmetry on the signed-axis crossing kernel.
For non-incident noncrossings, mask + transpose equals a sum of six
terms. All six vanish by full or mixed Lagrange moment bounds. -/
namespace Harborth.OrderFree
open Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {N M n k : ℕ} {A : Axis N} {P : Axis M}
variable {u : Fin N → K} {s : Fin M → K} (X : Tests A u n) (Y : Tests P s k)
variable (hN : N = 2*n) (hm : M = 2*n ∧ k = n ∨ M = 2*n+1 ∧ k = n+1)
    (hn : 2 ≤ n) (c : Coeff K n)
    (cross : ∀ i j, Cross A P i j → eval u s c i j = 0)

include hN hm hn
theorem key_gap (r a w b) (lt : r < w) (lt' : a < b) :
    key A P u s (eval u s c) (X.val r) (Y.val a) (X.val w) (Y.val b) = 0 := by
  have t := eval_ok X Y r w a b hN hm hn c
  exact t.2.1.trans (t.2.2 ⟨lt,lt'⟩)

include cross in
theorem key_sym (r a w b) :
    key A P u s (eval u s c) (X.val r) (Y.val a) (X.val w) (Y.val b) =
    key A P u s (eval u s c) (X.val w) (Y.val b) (X.val r) (Y.val a) := by
  let Z := weight u s (eval u s c) (X.val r) (Y.val a) (X.val w) (Y.val b)
  have z : weight u s (eval u s c) (X.val w) (Y.val b) (X.val r) (Y.val a) = rev Z := by
    funext i j
    simp only [rev,Z,weight]
    rw [eval_symm u s c i j]; ring
  have t := eval_ok X Y r w a b hN hm hn c
  have t' := eval_ok X Y w r b a hN hm hn c
  rw [key,key,t.2.1,t'.2.1,z,pair_rev]
  have h : pair Z (mask A P K + rev (mask A P K)) = pair Z (residue A P K) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases g : Cross A P i j
    · simp [Z,weight,cross i j g]
    by_cases hi : i.1 = j.1
    · simp [Z,weight,hi,CharTwo.add_self_eq_zero]
    by_cases hj : i.2 = j.2
    · simp [Z,weight,hj,CharTwo.add_self_eq_zero]
    exact congrArg (Z i j * ·) (mask_rev A P hi hj g)
  rw [pair_add,t.1] at h
  exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)

#print axioms key_sym
#print axioms key_gap
end
end Harborth.OrderFree
