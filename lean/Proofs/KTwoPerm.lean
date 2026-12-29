import KTwoDefs

namespace Harborth.Two
open Polynomial Harborth.Paper1

variable {K : Type} [Field K] {m n : ℕ}

/-- Permuting both the labels and the marked node preserves its weight. -/
theorem weight_perm {N : ℕ} (w : Fin N → K) (σ : Equiv.Perm (Fin N)) (j : Fin N) :
    lagrangeWeight (w ∘ σ) j = lagrangeWeight w (σ j) := by
  unfold lagrangeWeight
  congr 1
  apply Finset.prod_equiv σ
  · intro i
    simp
  · intro i _
    rfl

/-- Substituting the same field element twice agrees with diagonal restriction. -/
theorem atXY_diag (p : T K n) (x : K) : atXY p x x = row p x := by
  funext i j
  change ((p i j).eval (C x)).eval x = ((p i j).eval X).eval x
  induction p i j using Polynomial.induction_on' with
  | add f g hf hg => simp only [eval_add, hf, hg]
  | monomial d a => simp [eval_monomial]

/-- The local row pairing in its geometric order is the transitive detector
    in order coordinates, times the row-isolation scalar. -/
theorem row_perm (L : Labels K m n) (i : Row m) (σ : Equiv.Perm (Row n))
    (p : T K n) (l r : K[X]) (g : BivPoly K (n/2) ((n-1)/2)) :
    (∑ j : Row n, ∑ k : Row n,
      if σ.symm j < σ.symm k then testK L p l r g (i,j) (i,k) else 0) =
    (lagrangeWeight L.x i)^2 * l.eval (L.x i) * r.eval (L.x i) *
      transitiveForm (L.w ∘ σ) (row p (L.x i)) g := by
  unfold transitiveForm
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv σ _ _ ?_
  intro j
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv σ _ _ ?_
  intro k
  simp only [Equiv.symm_apply_apply, weight_perm, Function.comp_apply]
  split
  · simp only [testK, wt, sample, value, atXY_diag]
    ring
  · exact mul_zero _

theorem row_test_zero (L : Labels K m n) (i : Row m) (σ : Equiv.Perm (Row n))
    (p : T K n) (l r : K[X]) (g : BivPoly K (n/2) ((n-1)/2))
    (hl : l.eval (L.x i) ≠ 0) (hr : r.eval (L.x i) ≠ 0)
    (h : (∑ j : Row n, ∑ k : Row n,
      if σ.symm j < σ.symm k then testK L p l r g (i,j) (i,k) else 0) = 0) :
    transitiveForm (L.w ∘ σ) (row p (L.x i)) g = 0 := by
  rw [row_perm] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (lagrangeWeight_ne_zero L.hx i)) hl) hr)

#print axioms row_perm
#print axioms row_test_zero
end Harborth.Two
