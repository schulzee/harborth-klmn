import TwoEven47GridResidual
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000


def first (P : Coeff a d j) (m : ℕ) := X a d j (atOrder P m)
def kappa (P : Coeff a d j) (m : ℕ) := first P m + second P m
def correction (P : Coeff a d j) (m : ℕ) := xp a d * second P m

theorem num (P : Coeff a d j) (m : ℕ) :
    coeffs (numerator P) m =
      powT a d * lead (atOrder P m) + sr a d * Y a d j (atOrder P m) := by
  funext q p t r
  simp only [coeffs,numerator,Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C,Pi.add_apply,
    Pi.mul_apply,powT,lead,Finset.sum_apply,Y,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,sr,mul_sum,← sum_add_distrib,atOrder]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.2.2.val ≤ a
  · simp only [if_pos hi,if_neg (not_lt.mpr hi),sh,mono,Pi.smul_apply,smul_eq_mul,
      Pi.zero_apply,Nat.sub_eq_zero_of_le hi,Nat.sub_zero,min_eq_left hi,pow_zero]; ring
  have hp := p.isLt
  simp only [if_neg hi,if_pos (lt_of_not_ge hi),sh,mono,yp,Pi.smul_apply,
    smul_eq_mul,Pi.zero_apply,min_eq_right (le_of_not_ge hi)]
  rw [show d-1-(i.2.2.val-a) = a+d-1-i.2.2.val by omega,
    show s (d:=d) r ^ a = s r ^ (a-1) * s r by rw [← pow_succ]; congr 1;omega]
  ring

variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}
theorem num_eq (hf : f ∈ specA D j) (hn : Normalized f P)
    (m : ℕ) (hm : m ≤ j) :
    coeffs (numerator P) m + correction P m =
      Special.xi a d * kappa P m +
        (powT a d * edge P m + sr a d * (second P m + Y a d j (atOrder P m))) := by
  rw [num,← order_eq hf hn m hm]
  have e : Special.xi a d = xp a d + sr a d := rfl
  change _ + xp a d * second P m =
    Special.xi a d * (powT a d * Special.P a d j (atOrder P m) + second P m) + _
  rw [e]
  funext q p t r
  simp only [Pi.mul_apply,Pi.add_apply]
  ring_nf
  simp [CharTwo.two_eq_zero]

#print axioms num_eq
end
end Harborth.TwoEven47.Positive
