import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! Card 222, Proposition 5. Signed counts avoid truncated subtraction
when the dimension estimate is smaller than the number of crossings.
Index j in a range of length d−1 represents positive tier i = j+1. -/
namespace Harborth.EvenStage.Positive.Count
open Finset

def strip (a d i : ℤ) := (a-1-i)*(a*(d-i)-1)
def overlap (a d i : ℤ) := (a-1-i)*(d-1-i)
def baseline (a d : ℤ) := a*(a-1)*d*(d-1)

def D (a d : ℕ) : ℤ := ∑ j ∈ range (d-1), strip a d (j+1)
def loss (d : ℕ) : ℤ := ∑ j ∈ range (d-1), ((d:ℤ)-(j+1))

/-- Count the low box once and the two strips at each positive tier
with their common part subtracted once. -/
def support (a d : ℕ) : ℤ :=
  ((a*d-1).choose 2 : ℤ) + ∑ j ∈ range (d-1),
    (strip a d (j+1) + strip d a (j+1) - overlap a d (j+1))

def M (a d : ℕ) := support a d - baseline a d - D a d
def surplus (a d x : ℕ) := M a d - (x:ℤ)*((d:ℤ)^2 - loss d)

lemma strip_difference (a d i : ℤ) :
    strip d a i - overlap a d i = (d-1)*(d-1-i)*(a-i) := by
  unfold strip overlap
  ring

private lemma sum_product (u v s t : ℤ) (n : ℕ) :
    6 * (∑ j ∈ range n, (u-s*j)*(v-t*j)) =
      6*n*u*v - 3*n*(n-1:ℤ)*(u*t+v*s) + s*t*n*(n-1:ℤ)*(2*n-1:ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

theorem loss_value (d : ℕ) (hd : 1 ≤ d) : 2*loss d = (d:ℤ)*(d-1) := by
  have q := sum_product ((d:ℤ)-1) 1 1 0 (d-1)
  rw [Nat.cast_sub hd] at q
  have e : loss d = ∑ j ∈ range (d-1), ((d:ℤ)-1-1*j)*(1-0*j) := by
    apply sum_congr rfl
    intro j _
    ring
  rw [e]
  push_cast at q
  ring_nf at q ⊢
  omega

/-- Closed form for the column strip sum D, with n = d−1. -/
theorem D_value (a d : ℕ) :
    let n : ℤ := ↑(d-1)
    let u : ℤ := (a:ℤ)-2
    let v : ℤ := (a:ℤ)*(d-1:ℤ)-1
    6*D a d = 6*n*u*v - 3*n*(n-1)*(u*a+v) + a*n*(n-1)*(2*n-1) := by
  dsimp only
  have q := sum_product ((a:ℤ)-2) ((a:ℤ)*(d-1:ℤ)-1) 1 a (d-1)
  have e : D a d = ∑ j ∈ range (d-1),
      ((a:ℤ)-2-1*j)*((a:ℤ)*(d-1:ℤ)-1-(a:ℤ)*j) := by
    apply sum_congr rfl
    intro j _
    unfold strip
    ring
  rw [e,q]
  ring

/-- Removing D from the two-strip formula leaves just the row excess. -/
theorem row_excess (a d : ℕ) (hd : 1 ≤ d) :
    6*(support a d - D a d - ((a*d-1).choose 2 : ℤ)) =
      ((d:ℤ)-1)^2*(d-2:ℤ)*(3*(a:ℤ)-d) := by
  have e : support a d - D a d - ((a*d-1).choose 2 : ℤ) =
      ((d:ℤ)-1) * ∑ j ∈ range (d-1), ((d:ℤ)-2-1*j)*((a:ℤ)-1-1*j) := by
    unfold support D
    rw [add_sub_assoc,add_sub_cancel_left,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [add_sub_assoc,add_sub_cancel_left,strip_difference]
    ring
  have q := sum_product ((d:ℤ)-2) ((a:ℤ)-1) 1 1 (d-1)
  rw [e,mul_left_comm,q]
  push_cast [Nat.cast_sub hd]
  ring

end Harborth.EvenStage.Positive.Count
