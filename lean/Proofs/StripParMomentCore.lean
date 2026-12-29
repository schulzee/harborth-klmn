import StripWindow
import StripDefs
import CollisionEquivMonomial

/-! Card 120, Theorem 2. Convert polynomial degree bounds and
localized power moments to the hypotheses of the even window. -/
namespace Harborth.BasePaper.Pencil.Strip.Parallel
open Harborth.Collision MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [Fintype I] {p : ℕ}
set_option maxHeartbeats 1200000

private lemma symmetric_value (Q : Collision.Poly K) (sym : swapSlots Q = Q) (x y : K × K) :
    value Q x y = value Q y x := by
  conv_rhs => rw [← sym]
  unfold value
  rw [as_sum Q]
  simp only [map_sum,swap_monomial,eval_monomial,exp_prod,reverseExp,quad0,quad1,quad2,quad3]
  refine sum_congr rfl fun d _ => ?_
  change coeff d Q * (x.1 ^ d 0 * (x.2 ^ d 1 * (y.1 ^ d 2 * y.2 ^ d 3))) =
    coeff d Q * (y.1 ^ d 2 * (y.2 ^ d 3 * (x.1 ^ d 0 * x.2 ^ d 1)))
  ring

lemma triangular (A : Star.Data K I p p) (S : I → I → K)
    (mom : ∀ r t : Fin p, (∑ i, ∑ j, if A.idx i < A.idx j then
      A.w i * A.w j * S i j * A.x i^r.val * A.x j^t.val else 0) = 0)
    (g f : Fin p → K) :
    (∑ i, ∑ j, if A.idx i < A.idx j then A.test g i * A.test f j * S i j else 0) = 0 := by
  let H (i j : I) (r t : Fin p) := g r * f t * (if A.idx i < A.idx j then
      A.w i * A.w j * S i j * A.x i^r.val * A.x j^t.val else 0)
  have expand (i j : I) : (if A.idx i < A.idx j then A.test g i * A.test f j * S i j else 0) =
      ∑ r, ∑ t, H i j r t := by
    by_cases h : A.idx i < A.idx j
    · simp only [H,if_pos h,Star.Data.test,Star.evalV,mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp [H,h]
  have swap (i : I) : (∑ j, ∑ r, ∑ t, H i j r t) = ∑ r, ∑ t, ∑ j, H i j r t := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [expand,swap]
  rw [sum_comm]
  refine sum_eq_zero fun r _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  simp only [H,← mul_sum,mom,mul_zero]

lemma local_zero [CharP K 2] (A : Star.Data K I p p) (hp : 0 < p)
    (P : I → K × K) (Q : Collision.Poly K) (sym : swapSlots Q = Q)
    (diag : ∀ i, value Q (P i) (P i) = 0)
    (bound : ∀ x : K × K, ∃ H : Polynomial K, H.natDegree < p ∧
      ∀ j, H.eval (A.x j) = value Q x (P j))
    (mom : ∀ r t : Fin p, (∑ i, ∑ j, if A.idx i < A.idx j then
      A.w i * A.w j * value Q (P i) (P j) * A.x i^r.val * A.x j^t.val else 0) = 0)
    (i j : I) : value Q (P i) (P j) = 0 := by
  by_cases h : i = j
  · subst j; exact diag _
  let S := fun i j => value Q (P i) (P j)
  have sm (i f) : ∑ j, A.test f j * S i j = 0 := by
    obtain ⟨H,deg,hH⟩ := bound (P i)
    refine Eq.trans ?_ (A.prod_sum f (fun t => H.coeff t.val))
    refine sum_congr rfl fun j _ => ?_
    congr 1
    unfold S
    rw [← hH,Star.evalV,Fin.sum_univ_eq_sum_range (fun i => H.coeff i * A.x j ^ i)]
    have he := congrArg (Polynomial.eval (A.x j)) (H.as_sum_range_C_mul_X_pow' deg)
    simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X] using he
  exact window A hp S (fun _ _ => symmetric_value Q sym _ _) sm (triangular A S mom) i j h

#print axioms local_zero
end
end Harborth.BasePaper.Pencil.Strip.Parallel
