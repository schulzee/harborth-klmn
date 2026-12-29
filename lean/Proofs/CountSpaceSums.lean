import PositiveCount

/-! Card 224, Lemma 1. Discrete first and second differences of the
filtration dimension. The identities require no monotonicity. -/
namespace Harborth.EvenStage.Positive.Filtration
open Finset
variable (D : ℕ → ℤ)

def k (h : ℕ) := D (h+1) - D h

def w : ℕ → ℤ
  | 0 => k D 0
  | e+1 => k D (e+1) - k D e

theorem sum_w (n : ℕ) : ∑ e ∈ range (n+1), w D e = k D n := by
  induction n with
  | zero => simp [w]
  | succ n ih => rw [sum_range_succ,ih,w]; abel

variable (h0 : D 0 = 0)
include h0

theorem sum_ew (n : ℕ) :
    ∑ e ∈ range (n+1), (e:ℤ) * w D e = n * k D n - D n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ,ih,w,Nat.cast_succ]
    unfold k
    ring

theorem reconstruct_D {h n : ℕ} (le : h ≤ n) :
    D h = ∑ e ∈ range (n+1), max ((h:ℤ)-e) 0 * w D e := by
  rw [← sum_subset (range_mono (Nat.succ_le_succ le)) (by
    intro e _ out
    rw [max_eq_right (by simp only [mem_range] at out; omega),zero_mul])]
  calc
    D h = h * (∑ e ∈ range (h+1), w D e) - ∑ e ∈ range (h+1), (e:ℤ) * w D e := by
      rw [sum_w,sum_ew D h0]; ring
    _ = _ := by
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun e he => ?_
      rw [max_eq_left (by simp only [mem_range] at he; omega),sub_mul]

theorem sum_variance (n : ℕ) :
    (∑ h ∈ range n, ((h:ℤ) * k D h - D h)) =
      ∑ e ∈ range (n+1), (e:ℤ) * (n-e) * w D e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,← sum_ew D h0 n,← sum_add_distrib,
      sum_range_succ (n:=n+1),sub_self,mul_zero,zero_mul,add_zero]
    refine sum_congr rfl fun e _ => ?_
    rw [Nat.cast_succ]
    ring

#print axioms sum_variance
#print axioms reconstruct_D
end Harborth.EvenStage.Positive.Filtration
