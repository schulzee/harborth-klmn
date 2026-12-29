import TenScale
import TenEdge
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]
open Polynomial
set_option maxHeartbeats 1600000

variable {m n : ℕ} {B : Array4 K[X] m n} {N : ℕ}
def slice (B : Array4 K[X] m n) (j : I m) (k l : I n) (p : I m) :=
  ∑ q, B p q k l * bin K q.val j.val

lemma slice_src {j k l p} (ne : slice B j k l p ≠ 0) :
    ∃ q : I m, j.val ≤ q.val ∧ B p q k l ≠ 0 := by
  obtain ⟨q,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact ⟨q,le_of_not_gt fun lt => e (by rw [bin_zero _ _ lt,mul_zero]),left_ne_zero_of_mul e⟩

lemma slice_degree (j : I m) (k l : I n)
    (bd : ∀ i, (action B i j k l).natDegree ≤ N) :
    (shiftSlice (slice B j k l) Fin.val).natDegree ≤ N := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  ext i
  rw [shifted,coeff_zero]
  by_cases h : i < m+1
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (bd ⟨i,h⟩) hr)
  have z (j : I m) : bin K j.val i = 0 := bin_zero _ _ (by unfold I at j; omega)
  simp [z]

lemma edge_action (i M j : I m) (k l : I n) (t : ℕ) (hi : i.val+t = M.val)
    (cap : ∀ p q : I m, j.val ≤ q.val → B p q k l ≠ 0 → t ≤ p.val ∧ p.val ≤ M.val)
    (bd : ∀ p, (action B p j k l).natDegree ≤ N) :
    extract (action B) N i j k l = (X^t * slice B j k l M).coeff N := by
  have s (p) (h : slice B j k l p ≠ 0) : t ≤ p.val ∧ p.val ≤ M.val := by
    obtain ⟨q,le,nz⟩ := slice_src h
    exact cap p q le nz
  have e := edge _ M t N (by omega) s (slice_degree j k l bd)
  rw [show M.val-t=i.val by omega,shifted] at e
  exact e

lemma edge_bound (i M j : I m) (k l : I n) (t : ℕ) (hi : i.val+t = M.val)
    (cap : ∀ p q : I m, j.val ≤ q.val → B p q k l ≠ 0 → t ≤ p.val ∧ p.val ≤ M.val)
    (bd : ∀ p, (action B p j k l).natDegree ≤ N) (v : ℕ) (hv : N < v+t) :
    (slice B j k l M).coeff v = 0 := by
  have h := edge_action i M j k l t hi cap (N:=v+t) (fun p => (bd p).trans hv.le)
  rw [extract,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (bd i) hv),
    coeff_X_pow_mul'] at h
  simpa using h.symm

end
end Harborth.EvenStage.Ten

