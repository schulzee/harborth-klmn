import Descent

/-! Separate degree bounds for the ordinary-row descent in K2mn Lemma 3.3.
The outer variable is y and the coefficient variable is x. -/
namespace Harborth.Two
open Polynomial

def Box {K : Type} [Field K] (a b : ℕ) (p : K[X][X]) : Prop :=
  p.natDegree ≤ b ∧ ∀ j, (p.coeff j).natDegree ≤ a

variable {K : Type} [Field K] {a b : ℕ} {p q : K[X][X]}

theorem Box.diag (h : Box a b p) : (p.eval X).natDegree ≤ a + b := by
  rw [eval_eq_sum, Polynomial.sum_def]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  exact Nat.add_le_add (h.2 i) ((le_natDegree_of_mem_supp i hi).trans h.1)

theorem Box.left (h : Box a b p) (y : K) : (p.eval (C y)).natDegree ≤ a := by
  rw [eval_eq_sum, Polynomial.sum_def]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [← C_pow]
  exact (natDegree_mul_C_le _ _).trans (h.2 i)

theorem Box.right (h : Box a b p) (x : K) : (p.map (evalRingHom x)).natDegree ≤ b :=
  natDegree_map_le.trans h.1

/-- Recover the x-degree bound successively from the coefficients in y.
The j-th coefficient of (y-x)q is q_{j-1} - x q_j, with q_{-1}=0. -/
theorem Box.divide (h : Box a b ((X - C X) * q)) : Box a b q := by
  constructor
  · by_cases hz : q = 0
    · simp [hz]
    have deg := h.1
    rw [natDegree_mul (X_sub_C_ne_zero _) hz, natDegree_X_sub_C] at deg
    omega
  · intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have prev : ((X * q).coeff j).natDegree ≤ a := by
        cases j with
        | zero => simp
        | succ k => rw [coeff_X_mul]; exact ih k (Nat.lt_succ_self k)
      have deg := h.2 j
      rw [sub_mul, coeff_sub, coeff_C_mul] at deg
      have bound := (natDegree_sub_le _ _).trans (max_le prev deg)
      rw [sub_sub_cancel] at bound
      by_cases hz : q.coeff j = 0
      · simp [hz]
      rw [natDegree_X_mul hz] at bound
      omega

#print axioms Box.diag
#print axioms Box.left
#print axioms Box.right
#print axioms Box.divide
end Harborth.Two
