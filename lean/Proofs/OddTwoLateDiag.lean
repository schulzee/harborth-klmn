import OddTwoLateExchange
import OddTwoLateSlice

/-! §5. Alternation of the next quotient at arbitrary row and column counts.
The proof uses total column degree, so the column powers d and d+1 are allowed. -/
namespace Harborth.EvenStage.OddTwo.Late
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}

theorem diagonal (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
    (ha : 3 ≤ a) (hd : 3 ≤ d) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (ind : D.JointIndependent) {i : ℕ} {J B : Arr K a d}
    (c : cap (i+1) B) (sy : sym B) (cr : cross D B) (dv : div J B)
    (sq : square (D.along (root r t)) J) : ∀ p k, B p p k k = 0 := by
  have diag := local_diag D adj ind hd (eval B) (fun _ => row_poly hd c sy _)
    (equal_tests D r t ho adj c sy dv sq) (by
      intro j k p q jk pq
      unfold Data.matrix
      split
      · next bit => rw [cr j p k q jk pq bit,mul_zero]
      exact zero_mul _)
  exact zero_coeff D ha hd sy fun u s =>
    (row_degree c u).zero D.hx (by simp) (fun p => diag p u) s

#print axioms diagonal
end
end Harborth.EvenStage.OddTwo.Late
