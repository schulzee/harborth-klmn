import Even47CompareTests
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {p q α β : ℕ}

theorem Ready.horizontal (dd : 0 < d) (g : Ready D ha i J) :
    HorizontalTests D (wSlot a d * J) := by
  cases i with
  | zero =>
    have z := g.original
    rw [pow_zero,one_mul] at z
    exact horizontal_zero z
  | succ i => exact g.prev_tests dd

theorem h_slide (t : HorizontalTests D (wSlot a d * J))
    (hp : p < d) (hq : q+p < 2*d) (he : α < a) (hl : β < a) :
    hmon D J p (α+1) q β = hmon D J p α q (β+1) := by
  have z := t p α q β hp he hq (by omega)
  unfold hmon at *
  apply CharTwo.add_eq_zero.mp
  rw [← hh_split]
  refine Eq.trans ?_ z
  apply congrArg (HH D)
  funext b r k l
  simp only [Pi.mul_apply,Pi.add_apply,mono,wSlot,pow_succ];ring

theorem h_walk (t : HorizontalTests D (wSlot a d * J))
    (hp : p < d) (hq : q+p < 2*d) (n : ℕ) (he : α+n < a) (hl : β+n < a) :
    hmon D J p (α+n) q β = hmon D J p α q (β+n) := by
  induction n generalizing β with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,h_slide t hp hq (by omega) (by omega),
      ih (β:=β+1) (by omega) (by omega),show β+1+n=β+(n+1) by omega]

theorem h_swap (t : HorizontalTests D (wSlot a d * J))
    (hp : p < d) (hq : q+p < 2*d) (he : α < a) (hl : β < a) :
    hmon D J p α q β = hmon D J p β q α := by
  rcases le_total α β with l|l
  · simpa only [Nat.add_sub_of_le l] using
      (h_walk (α:=α) (β:=α) t hp hq (β-α) (by omega) (by omega)).symm
  · simpa only [Nat.add_sub_of_le l] using
      h_walk (α:=β) (β:=β) t hp hq (α-β) (by omega) (by omega)

#print axioms h_swap
end
end Harborth.Even47.Ordered
