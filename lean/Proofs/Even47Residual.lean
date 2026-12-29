import Even47Normalize
namespace Harborth.Even47.Limits
open Harborth.EvenStage.OrderOne.Shift Polynomial
noncomputable section
variable {k I : Type} [Field k] {a d : ℕ}

theorem residual_powers (b : Fin (a+d)) (f : Fr k) (p : k[X])
    (hn : inc p = inc (X : k[X]) ^ min b.val (a-1) * f) :
    let ε := inc (X : k[X])
    inc (X^(b.val-(a-1))*p) = ε^b.val*f ∧
    inc (X^(a-1-b.val)*p) = ε^(a-1)*f := by
  dsimp only
  simp only [map_mul,map_pow,hn,← mul_assoc,← pow_add,
    show b.val-(a-1)+min b.val (a-1) = b.val by omega,
    show a-1-b.val+min b.val (a-1) = a-1 by omega, and_self]

theorem at_zero (p : k[X]) (r : ℕ) :
    (X^r*p).coeff 0 = if r = 0 then p.coeff 0 else 0 := by
  rw [coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_X]
  split
  · next h => simp [h,coeff_zero_eq_eval_zero]
  · next h => simp [zero_pow h]

/-- Exact limits indexed by the original Z power. In the second polynomial
the u power is a+d-1-b, so its order is reversed. -/
theorem residual_limits (ha : 0 < a) (p : Coeff k[X] I a d)
    (v : Coeff k I a d) (hp : ∀ i, (p i).coeff 0 = v i)
    (i : I) (b : Fin (a+d)) :
    (X^(b.val-(a-1))*p (i,b)).coeff 0 =
      (if h : b.val < a then left v (i,⟨b.val,h⟩) else 0) ∧
    (X^(a-1-b.val)*p (i,b)).coeff 0 =
      (if h : a ≤ b.val then right v (i,⟨a+d-1-b.val,by omega⟩)
       else if b.val = a-1 then v (i,b) else 0) := by
  rw [at_zero,at_zero,hp]
  constructor
  · split <;> split <;> first | rfl | omega
  · by_cases hb : a ≤ b.val
    · rw [dif_pos hb, if_pos (by omega : a-1-b.val = 0)]
      change v (i,b) = v (i,⟨a+d-1-(a+d-1-b.val),_⟩)
      congr 2
      exact Fin.ext (by dsimp; omega)
    · rw [dif_neg hb]
      split <;> split <;> first | rfl | omega

#print axioms residual_powers
#print axioms residual_limits
end
end Harborth.Even47.Limits
