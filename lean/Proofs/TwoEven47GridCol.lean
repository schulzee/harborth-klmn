import TwoEven47GridRow
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {D : B1 a d} {v : Small a d j} {h : ℕ}

def term (v : Small a d j) (q : A d) (p : A a) (t : A d) (i : Box a d j) :=
  (u q+u t)*v i *u q^i.2.1.val*s p^i.1.val*u t^(a+d-1-i.2.2.val)

theorem col_X (hv : v ∈ limA D j) (hh : h < a) (q : A d) (p : A a) (t : A d) (r : A a) :
    col h (X a d j v) q p t r =
      ∑ i : Box a d j, if h+1=a ∧ i.2.2.val=a then term v q p t i else 0 := by
  unfold col
  simp_rw [wz_X hv]
  simp only [lead,Finset.sum_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.2.2.val ≤ a
  · simp only [if_pos hi,Pi.smul_apply,smul_eq_mul,mono,pow_zero]
    have w := top (s_injective (a:=a) (d:=d)) hh hi
      ((u q+u t)*v i*u q^i.2.1.val*s p^i.1.val*u t^(d-1))
    refine Eq.trans ?_ (w.trans ?_)
    · exact sum_congr rfl fun _ _ => by ring
    split
    · unfold term; rw [show a+d-1-i.2.2.val = d-1 by omega]
    rfl
  simp [hi,show i.2.2.val ≠ a by omega]

theorem col_Y (v : Small a d j) (ha : 0 < a) (q : A d) (p : A a) (t : A d) (r : A a) :
    col (a-1) (Y a d j v) q p t r =
      ∑ i : Box a d j, if a < i.2.2.val then term v q p t i else 0 := by
  simp only [col,Y,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Pi.mul_apply,Finset.sum_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  split_ifs with hi
  · have g := peak (s_injective (a:=a) (d:=d)) (h:=a-1) (l:=a-1)
      (by omega) (by omega) (term v q p t i) (s p)
    rw [if_pos (by omega)] at g
    refine Eq.trans ?_ g
    apply sum_congr rfl
    intro z _
    simp only [wz,Pi.smul_apply,smul_eq_mul,mono,yp,term]
    ring
  simp

#print axioms col_X
#print axioms col_Y
end
end Harborth.TwoEven47.Special
