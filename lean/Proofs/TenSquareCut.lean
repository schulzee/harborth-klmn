import TenSquareSlice
namespace Harborth.EvenStage.Ten.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1000000

variable (D : Data K 9 10) (J : Arr K)

variable [CharP K 2] (i : Col) (Q : Tri K 9) (wd : Tri.Width 4 Q)
  (eq : ∀ s y, eval J (D.u i) s (D.u i) y = (s+y)^2 * Tri.value Q s y)
  (cap : ∀ f g e h, J f g e h ≠ 0 → e.val+h.val ≤ 6)

include wd eq cap
open Harborth.ParallelSmallOdd in
lemma cut (b : Row) (hb : 2 ≤ b.val) : Q 3 b = 0 := by
  let c (j : Row) := ∑ f, ∑ g, ∑ e, ∑ h,
    if e.val=5 ∧ h.val=j.val then J f g e h * D.u i ^ f.val * D.u i ^ g.val else 0
  have ex (y : K) : series c y = rowStrip J 5 (D.u i) (D.u i) y := by
    simp only [series,c,smul_eq_mul,mul_sum,rowStrip]
    rw [commute]
    refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => sum_congr rfl fun e _ =>
      sum_congr rfl fun h _ => ?_
    rw [sum_eq_single_of_mem (⟨h.val,by omega⟩ : Row) (mem_univ _)]
    · simp only [and_true]; split <;> ring
    intro j _ ne
    rw [if_neg (fun h => ne (Fin.ext h.2.symm)),mul_zero]
  have z (a) : series (fun j => Q 3 j - c j) (D.x a) = 0 := by
    rw [← sub_self (series c (D.x a))]
    conv_rhs => lhs; rw [ex,top_slice D J i Q wd eq]
    simp only [series,smul_eq_mul,sub_mul,sum_sub_distrib,slice,mul_comm (D.x a ^ _)]
  have e := series_inj D.hx le_rfl z b
  rw [sub_eq_zero.mp e]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ =>
    sum_eq_zero fun h _ => ?_
  split
  · rw [show J f g e h = 0 by by_contra ne; have := cap f g e h ne; omega,zero_mul,zero_mul]
  · rfl

end
end Harborth.EvenStage.Ten.Square

