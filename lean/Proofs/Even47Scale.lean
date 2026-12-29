import Even47Grid
/-! The last arithmetic step of Theorem 1. One explicit copy factor suffices. -/
namespace Harborth.Even47

theorem square_le_exp (r : ℕ) (hr : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ 2 r]
    nlinarith

theorem copy_factor (N : ℕ) : ∃ t : ℕ, 2 ≤ t ∧ error (t*N) < t^4 := by
  let r := 4 + 2*N + 100*N^3
  have hr : 4 ≤ r := by unfold r; omega
  have hn : N ≤ 2^N := (Nat.lt_two_pow_self).le
  have hlog : Nat.clog 2 (2*((2^r)*N)^2) ≤ 3*r := by
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ 2*((2^r)*2^N)^2 := by gcongr
      _ = 2^(1+(r+N)*2) := by rw [pow_add 2 1 ((r+N)*2), pow_one, pow_mul 2 (r+N) 2, pow_add 2 r N]
      _ ≤ 2^(3*r) := by
        apply Nat.pow_le_pow_right (by decide)
        unfold r
        omega
  have h : (50 + 10 * Nat.clog 2 (2*((2^r)*N)^2)) * N^3 < 2^r := by
    apply lt_of_lt_of_le _ (square_le_exp r hr)
    have small : 50 + 10 * Nat.clog 2 (2*((2^r)*N)^2) ≤ 50*r := by omega
    have strict : 50*N^3 < r := by unfold r; omega
    calc
      _ ≤ 50*r*N^3 := Nat.mul_le_mul_right _ small
      _ = r*(50*N^3) := by ring
      _ < r*r := Nat.mul_lt_mul_of_pos_left strict (by omega)
      _ = r^2 := (sq _).symm
  have ht : 2 ≤ 2^r := by
    have := square_le_exp r hr
    nlinarith
  refine ⟨2^r,ht,?_⟩
  unfold error
  rw [mul_pow (2^r) N 3, mul_left_comm _ ((2^r)^3) (N^3), pow_succ (2^r) 3]
  exact Nat.mul_lt_mul_of_pos_left h (by positivity)

/-- The input is (10.5) for all copy factors. It still needs the drawing construction,
the exact reduction and the general grid bound. -/
theorem remove_error (N : ℕ) (gap : ℤ)
    (copies : ∀ t : ℕ, 2 ≤ t → -(error (t*N) : ℤ) ≤ (t:ℤ)^4 * gap) :
    0 ≤ gap := by
  obtain ⟨t, ht, he⟩ := copy_factor N
  have small : (error (t*N) : ℤ) < (t:ℤ)^4 := by exact_mod_cast he
  by_contra hn
  have bad := mul_le_mul_of_nonneg_left (show gap ≤ -1 by omega)
    (show (0:ℤ) ≤ (t:ℤ)^4 by positivity)
  linarith only [copies t ht, small, bad]

#print axioms copy_factor
#print axioms remove_error
end Harborth.Even47
