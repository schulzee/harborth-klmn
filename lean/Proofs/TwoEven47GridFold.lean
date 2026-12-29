import TwoEven47GridHigh
import TwoEven47GridBHigh
import TwoEven47GridP
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path Harborth.TwoEven47.Grid
def row (h : ℕ) (J : Slot a d) : Slot a d := fun q p _ r =>
  ∑ t, weight u t * u t ^ h * (wz a d * J) q p t r

def col (h : ℕ) (J : Slot a d) : Slot a d := fun q p t _ =>
  ∑ r, weight s r * s r ^ h * (wz a d * J) q p t r

theorem row_test (D : B1 a d) (J : Slot a d) (e : Powers) :
    horizontal D (fun r q p => ∑ t, weight u t * (wz a d * rev J * mono (a:=a) (d:=d) e : Slot a d) t r q p) =
      atA D (row e.u J) e.y e.v e.s := by
  simp only [horizontal,atA,row,base,mul_sum,Pi.mul_apply,wz,rev,mono]
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro t _
  by_cases g : p = r
  · subst r; simp [CharTwo.add_self_eq_zero]
  rw [D.separate (.inr (.inl r)) (.inl (p,q)) (by simp [ends,g])]
  ring

theorem col_test (D : B1 a d) (J : Slot a d) (e : Powers) :
    vertical D (fun t q p => ∑ r, weight s r * (wz a d * rev J * mono (a:=a) (d:=d) e : Slot a d) t r q p) =
      atB D (col e.s J) e.y e.v e.u := by
  simp only [vertical,atB,col,base,mul_sum,Pi.mul_apply,wz,rev,mono]
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro r _
  by_cases g : q = t
  · subst t; simp [CharTwo.add_self_eq_zero]
  rw [D.separate (.inr (.inr t)) (.inl (p,q)) (by simp [ends,g])]
  ring

theorem fold (D : B1 a d) (J : Slot a d) (e : Powers) :
    form D J (mono e) =
      atA D (row e.u J) e.y e.v e.s + atB D (col e.s J) e.y e.v e.u := by
  rw [via_form]
  change viaSum D (wz a d * rev J * mono e) = _
  rw [via_free,row_test,col_test]

#print axioms fold
end
end Harborth.TwoEven47.Special
