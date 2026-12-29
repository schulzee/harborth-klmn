import TwoEven47GridPeak
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {D : B1 a d} {v : Small a d j} {h : ℕ}

theorem wz_X (hv : v ∈ limA D j) (q : A d) (p : A a) (t : A d) (r : A a) :
    (wz a d * X a d j v) q p t r =
      (u q+u t)*(u t^(d-1)*lead v q p q r) := by
  have e : lead v q p q r = lead v q p t r := by
    simp only [lead,Finset.sum_apply]
    apply sum_congr rfl; intro i _
    split <;> simp [mono]
  rw [e,← divided hv]
  change (s p+s r)*(u q+u t)*(u t^(d-1)*P a d j v q p t r) = _
  simp only [Pi.mul_apply,xi]
  ring

theorem row_X (hv : v ∈ limA D j) (hh : h < d) :
    row h (X a d j v) = if h+1=d then lead v else 0 := by
  funext q p t r
  unfold row
  simp_rw [wz_X hv]
  rw [peak u_injective hh (by omega)]
  have e : lead v q p q r = lead v q p t r := by
    simp only [lead,Finset.sum_apply]
    apply sum_congr rfl; intro i _
    split <;> simp [mono]
  rw [e,show d-1+1=d by omega]
  split <;> simp_all

theorem row_Y (v : Small a d j) (hh : h < d) : row h (Y a d j v) = 0 := by
  funext q p t r
  simp only [row,Y,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Pi.mul_apply,Finset.sum_apply,mul_sum,Pi.zero_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  split_ifs with hi
  · have g := peak (u_injective (a:=a) (d:=d)) hh
      (show a+d-1-i.2.2.val < d by omega)
      ((s p+s r)*v i*u q^i.2.1.val*s p^i.1.val*s r^(a-1)) (u q)
    rw [if_neg (by omega)] at g
    refine Eq.trans ?_ g
    apply sum_congr rfl
    intro z _
    simp only [wz,Pi.smul_apply,smul_eq_mul,mono,yp]
    ring
  simp

#print axioms row_X
#print axioms row_Y
end
end Harborth.TwoEven47.Special
