import Even47Variance

/-! Round 93, Input 1 and Corollary 8. The two complementary lists of degrees
give the exact cost of the diagonal steps for either parity of the outer size.
All quantities are integral. Index t means width floor(n/2)-t. -/
namespace Harborth.TwoEven47
open Finset Even47

def charge (n t e : ℕ) : ℤ :=
  max ((n/2 : ℕ) - (t:ℤ) - e) 0 + max ((n/2 : ℕ) - (t:ℤ) - (n-e:ℤ)) 0

def cost (n : ℕ) (m : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ e ∈ range (n+1), charge n t e * m e

theorem charge_nonneg (n t e : ℕ) : 0 ≤ charge n t e := by
  unfold charge; omega

theorem cost_nonneg (n t : ℕ) {m : ℕ → ℤ} (hm : ∀ e, 0 ≤ m e) :
    0 ≤ cost n m t :=
  sum_nonneg fun e _ => mul_nonneg (charge_nonneg ..) (hm e)

theorem telescope (n e : ℕ) (he : e ≤ n) :
    2*(∑ t ∈ range (n/2), charge n t e) = charge n 0 e * (charge n 0 e + 1) := by
  let q (t : ℕ) := charge n t e * (charge n t e + 1)
  have step (t : ℕ) : 2 * charge n t e = q t - q (t+1) := by
    unfold q
    by_cases h : charge n t e = 0
    · have h' : charge n (t+1) e = 0 := by unfold charge at *; omega
      rw [h,h']; ring
    have h' : charge n (t+1) e = charge n t e - 1 := by unfold charge at *; omega
    rw [h']; ring
  rw [mul_sum,sum_congr rfl (fun t _ => step t),sum_range_sub']
  have endval : charge n (n/2) e = 0 := by unfold charge; omega
  unfold q
  rw [endval]; ring

theorem charge_square (n e : ℕ) :
    ((2:ℤ)*e-n)^2 - Parity.eps n =
    4*charge n 0 e * (charge n 0 e + (n%2 : ℕ)) := by
  have h : |(2:ℤ)*e-n| = 2*charge n 0 e + (n%2 : ℕ) := by
    unfold charge
    rw [abs_eq_max_neg]; omega
  unfold Parity.eps
  rw [← sq_abs, h]
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with r|r <;> rw [r] <;> push_cast <;> ring

theorem cost_sum (n : ℕ) (m : ℕ → ℤ) :
    8*(∑ t ∈ range (n/2), cost n m t) - 4*(1-Parity.eps n)*cost n m 0 =
      BipTable.eightVariance n m := by
  unfold cost BipTable.eightVariance
  rw [sum_comm,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  rw [← sum_mul,charge_square]
  unfold Parity.eps
  have h := telescope n e (by simp only [mem_range] at he; omega)
  linear_combination 4*m e*h

#print axioms cost_sum
end Harborth.TwoEven47
