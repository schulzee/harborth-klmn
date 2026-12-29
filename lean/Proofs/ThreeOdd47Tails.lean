import ThreeOdd47Variance
import TwoEven47Dual

/-! The two complementary graph charges at width d−s telescope to the
tail sum of the centered marginal list. -/
namespace Harborth.ThreeOdd47
open Finset Harborth.EvenStage.Positive.Filtration
open Harborth.TwoEven47 (charge cost list_cost graphs dualGraphs)
variable {d : ℕ} (m : ℕ → ℤ)

theorem charge_step (d s e : ℕ) :
    charge (2*d+1) s e - charge (2*d+1) (s+1) e =
      if s < beta d e then 1 else 0 := by
  unfold charge beta
  split <;> omega

theorem charge_tails (s : ℕ) (hs : s ≤ d) :
    cost (2*d+1) m s = ∑ t ∈ Ico s d, marginal d m t := by
  have differ (t : ℕ) : marginal d m t =
      cost (2*d+1) m t - cost (2*d+1) m (t+1) := by
    unfold cost marginal
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    rw [← sub_mul,charge_step,ite_mul,one_mul,zero_mul]
  have z : cost (2*d+1) m d = 0 := by
    apply sum_eq_zero
    intro e he
    rw [mem_range] at he
    exact mul_eq_zero_of_left (by unfold charge; omega) _
  simp_rw [differ]
  rw [← neg_inj, ← sum_neg_distrib]
  simp only [neg_sub,sum_Ico_sub (cost (2*d+1) m) hs,z,zero_sub]

theorem marginal_decr (hm : ∀ e, 0 ≤ m e) (s : ℕ) :
    marginal d m (s+1) ≤ marginal d m s := by
  apply sum_le_sum
  intro e _
  split_ifs <;> have := hm e <;> omega

variable {α L : Type} [Field L] [Infinite L] [Fintype α]
variable (y : O d → L) (M : O d → Matrix α α L)

theorem both_tails (hy : Function.Injective y) (s : ℕ) (hs : s ≤ d) :
    D y (graphs M) (d-s) + D y (dualGraphs M) (d-s) =
      ∑ t ∈ Ico s d, marginal d (w (D y (graphs M))) t := by
  have e : (2*d+1)/2 = d := by omega
  rw [← charge_tails _ s hs,list_cost y M hy (by omega),e]

#print axioms both_tails
end Harborth.ThreeOdd47
