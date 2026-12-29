import EvenScalarStages
import EvenStageEight
namespace Harborth.EvenScalar.Grid
open Polynomial Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : Coeff K}
variable (G : Grid K (2*a) (2*d))

def restriction (a : ℕ) (J : Coeff K) (p q : ℕ) : K[X] :=
  ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    C (A J p q e h) * Polynomial.X^(e.val+h.val)

theorem restriction_eval (p q : ℕ) (x : K) :
    (restriction a J p q).eval x = diag a J p q x := by
  simp only [restriction,diag,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,pow_add]

theorem restriction_degree (s : StageCaps a d i J) (hd : 3 ≤ d) {p : ℕ} (hp : d-2 ≤ p)
    (q : ℕ) : (restriction a J p q).natDegree ≤ 2*a-2 := by
  apply natDegree_sum_le_of_forall_le
  intro e _
  apply natDegree_sum_le_of_forall_le
  intro h _
  rw [← Q_eq s hd p hp]
  by_cases z : Q d J p q e h = 0
  · simp [z]
  have := Q_caps s z
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))

theorem diagonal_from_rows (s : StageCaps a d i J) (ha : 3 ≤ a) (hd : 3 ≤ d)
    (zero : ∀ r, diag a J (d-2) (d-2) (G.s r) = 0)
    (sym : ∀ r, diag a J (d-2) (d-1) (G.s r) = diag a J (d-1) (d-2) (G.s r)) :
    Alternating a J (d-2) := by
  have vanish (P : K[X]) (cap : P.natDegree ≤ 2*a-2) (z : ∀ r, P.eval (G.s r) = 0) :
      P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ G.hs z
    rw [Fintype.card_fin]; omega
  have top {p q : ℕ} (hp : d-2 ≤ p) (tot : 2*d ≤ p+q+2) (x : K) :
      diag a J p q x = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro h _
    have z : Q d J p q e h = 0 := by
      by_contra nz; have := Q_caps s nz; omega
    rw [← Q_eq s hd p hp,z,zero_mul]
  intro q x
  split
  · rfl
  next lt =>
    split
    next gt =>
      by_cases big : d ≤ q
      · rw [top le_rfl (by omega),top (by omega) (by omega)]
      have eq : q = d-1 := by omega
      subst q
      have z := vanish (restriction a J (d-2) (d-1) - restriction a J (d-1) (d-2))
        (natDegree_sub_le _ _ |>.trans (max_le (restriction_degree s hd le_rfl _)
          (restriction_degree s hd (by omega) _))) (by
            intro r; rw [eval_sub,restriction_eval,restriction_eval,sym,sub_self])
      rw [← restriction_eval,← restriction_eval,sub_eq_zero.mp z]
    have eq : q = d-2 := by omega
    subst q
    have z := vanish _ (restriction_degree s hd le_rfl (d-2)) (by
      intro r; rw [restriction_eval,zero])
    rw [← restriction_eval,z,eval_zero]

#print axioms diagonal_from_rows
end
end Harborth.EvenScalar.Grid
