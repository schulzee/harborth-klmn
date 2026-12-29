import TwoEven47GridNumerator
import TwoEven47GridAPI
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem twice (L : Slot a d) : L + L = 0 := by
  funext q p t r
  simp only [Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]

def cumul (P : Coeff a d j) : ℕ → Slot a d
  | 0 => kappa P 0
  | m+1 => kappa P (m+1) + V a d * cumul P m

theorem num_correct (hf : f ∈ specA D j) (hn : Normalized f P)
    (m : ℕ) (hm : m ≤ j) :
    conv (numerator P) m + correction P m = Special.xi a d * cumul P m := by
  induction m with
  | zero =>
    change coeffs (numerator P) 0 + correction P 0 = _
    rw [num_eq hf hn _ hm,edge_zero,second_zero,twice,mul_zero,mul_zero,zero_add,add_zero,cumul]
  | succ m ih =>
    rw [conv_succ,add_right_comm,num_eq hf hn _ hm,advance,add_assoc _ (Y _ _ _ _),
      twice, add_zero,add_comm (powT _ _ * _),← move]
    rw [add_assoc,← mul_add,add_comm (xp _ _ * _),← correction,ih (by omega),cumul]
    ring

#print axioms num_correct
end
end Harborth.TwoEven47.Positive
