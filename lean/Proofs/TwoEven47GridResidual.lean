import TwoEven47GridEdge
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem rest_edge (P : Coeff a d j) (m : ℕ) (hm : m ≤ j) :
    Special.rest a d (edge P m) = edge P m := by
  rw [edge,map_sum]
  apply sum_congr rfl
  intro i _
  rw [edgePart]
  split
  · rw [map_smul,rest_mono _ _ _ (by omega)]
    simp only [normal,Nat.add_sub_cancel,min_eq_right (by omega : a ≤ i.1.val+(i.2.2.val-a)+a)]
  rw [map_zero]

theorem order_eq (hf : f ∈ specA D j) (hn : Normalized f P)
    (m : ℕ) (hm : m ≤ j) :
    Special.xi a d * Special.P a d j (atOrder P m) + edge P m = lead (atOrder P m) := by
  have eq : Special.rest a d (lead (atOrder P m)) = Special.rest a d (edge P m) := by
    funext q p t r
    have h (b : A a) : lead (atOrder P m) q b t b = edge P m q b t b := by
      apply CharTwo.add_eq_zero.mp
      rw [← edge_diag,last_zero hf hn,Polynomial.coeff_zero]
    simp only [Special.rest,LinearMap.coe_mk,AddHom.coe_mk,h]
  rw [rest_edge P m hm] at eq
  rw [← eq,p_eq]

#print axioms order_eq
end
end Harborth.TwoEven47.Positive
