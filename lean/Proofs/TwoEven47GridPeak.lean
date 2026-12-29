import TwoEven47GridFold
import TwoEven47GridRead
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {n h l : ℕ} {k : Type} [Field k] [CharP k 2]

theorem peak {x : A n → k} (hx : Function.Injective x)
    (hh : h < n) (hl : l < n) (c b : k) :
    ∑ p, weight x p * x p ^ h * ((b+x p) * (x p ^ l * c)) =
      if h+1=n ∧ l+1=n then c else 0 := by
  have t : (∑ p, weight x p * x p ^ h * ((b+x p) * (x p ^ l * c))) =
      b*c*(∑ p, weight x p * x p ^ (h+l)) + c*(∑ p, weight x p * x p ^ (h+l+1)) := by
    simp only [mul_sum,← sum_add_distrib,pow_add,pow_one]
    exact sum_congr rfl fun _ _ => by ring
  rw [t,Even47.Ordered.free hx (by omega),power hx _ (by rw [Fintype.card_fin];omega),Fintype.card_fin]
  split_ifs <;> first | omega | simp

theorem top {x : A n → k} (hx : Function.Injective x)
    (hh : h < n) (hl : l ≤ n) (c : k) :
    ∑ p, weight x p * x p ^ h * (x p ^ l * c) =
      if h+1=n ∧ l=n then c else 0 := by
  have t : (∑ p, weight x p * x p ^ h * (x p ^ l * c)) =
      c*(∑ p, weight x p * x p ^ (h+l)) := by
    simp only [mul_sum,pow_add]
    exact sum_congr rfl fun _ _ => by ring
  rw [t,power hx _ (by rw [Fintype.card_fin];omega),Fintype.card_fin]
  split_ifs <;> first | omega | simp

#print axioms peak
#print axioms top
end
end Harborth.TwoEven47.Special
