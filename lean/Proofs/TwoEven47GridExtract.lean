import TwoEven47GridPeel
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Polynomial

def V (a d : ℕ) : Slot a d := fun _ _ t r => s r * u t
def conv (R : Tab a d) (m : ℕ) := coeffs (peel^[m] R) 0

theorem peel_coeff (R : Tab a d) (q p t r) (m n : ℕ) :
    (peel^[m] R q p t r).coeff (n+1) = (R q p t r).coeff (n+1+m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',peel,coeff_add,coeff_C,if_neg (by omega),add_zero,
      coeff_divX,ih,show n+1+1+m=n+1+(m+1) by omega]

theorem conv_succ (R : Tab a d) (m : ℕ) :
    conv R (m+1) = coeffs R (m+1) + V a d * conv R m := by
  funext q p t r
  simp only [conv,coeffs,Function.iterate_succ_apply',peel,coeff_add,coeff_C_zero,coeff_divX,
    peel_coeff,V,Pi.add_apply,Pi.mul_apply,zero_add,add_comm 1 m]

theorem extract {D : B1 a d} {R : Tab a d} {L : Slot a d}
    (h : rational D R L = 0) (m : ℕ) : M D (L * conv R m) = 0 := by
  have h0 : rational D (peel^[m] R) L = 0 := by
    induction m with
    | zero => exact h
    | succ m ih => rw [Function.iterate_succ_apply']; exact peel_zero ih
  exact init_zero h0

#print axioms conv_succ
#print axioms extract
end
end Harborth.TwoEven47.Positive
