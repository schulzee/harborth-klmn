import TwoEven47GridLabels
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

/-- Consecutive powers on an inverse-labelled rectangular grid.
A single argument also covers unequal axes. -/
theorem vanish_rect {Z : Type} [Field Z] {n m l : ℕ} {v : Fin n → Z}
    (hv : Function.Injective v) (nz : ∀ i, v i ≠ 0) (hm : 0 < m) (hl : 0 < l)
    (cap : n+1 ≤ m+l) (f : Fin n → Z)
    (h : ∀ i : Fin m, ∀ j : Fin l, ∑ p, v p ^ i.val * (v p)⁻¹ ^ j.val * f p = 0) :
    f = 0 := by
  have z : (fun p => (v p)⁻¹ ^ (l-1) * f p) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv
    intro e
    let i : Fin m := ⟨e.val-(l-1),by omega⟩
    let j : Fin l := ⟨(l-1)-e.val,by omega⟩
    have eq : e.val+j.val = i.val+(l-1) := by simp only [i,j]; omega
    rw [← h i j]
    apply sum_congr rfl
    intro p _
    rw [mul_comm _ (v p ^ e.val),← mul_assoc,inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv]
    apply congrArg (· * f p)
    rw [div_eq_div_iff (pow_ne_zero _ (nz p)) (pow_ne_zero _ (nz p)),← pow_add,← pow_add,eq]
  funext p
  exact (mul_eq_zero.mp (show (v p)⁻¹ ^ (l-1) * f p = 0 from congrFun z p)).resolve_left
    (pow_ne_zero _ (inv_ne_zero (nz p)))

#print axioms vanish_rect
end
end Harborth.TwoEven47.Special
