import TwoEven47GridFreeTarget
import TwoEven47GridZero
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
def atOrder (P : Coeff a d j) (m : ℕ) : Small a d j := fun i => (P i).coeff m
def shifted (i : Box a d j) (l : ℕ) : Powers :=
  ⟨i.2.1.val,i.1.val+l,d-1-(i.2.2.val-a)+l,a-1⟩

def part (P : Coeff a d j) (m : ℕ) (i : Box a d j) : Slot a d :=
  ∑ l ∈ range (m+1), if a+l < i.2.2.val then (P i).coeff (m-l) • mono (shifted i l) else 0

def edgePart (P : Coeff a d j) (m : ℕ) (i : Box a d j) : Slot a d :=
  if a < i.2.2.val ∧ i.2.2.val-a ≤ m then
    (P i).coeff (m-(i.2.2.val-a)) • mono ⟨i.2.1.val,i.1.val+(i.2.2.val-a),0,a⟩ else 0

def second (P : Coeff a d j) (m : ℕ) := ∑ i, part P m i
def edge (P : Coeff a d j) (m : ℕ) := ∑ i, edgePart P m i

def xp (a d : ℕ) : Slot a d := fun _ p _ _ => s p
def sr (a d : ℕ) : Slot a d := fun _ _ _ r => s r
def yt (a d : ℕ) : Slot a d := fun _ _ t _ => u t

def shiftBox (a d j m : ℕ) (e : Powers) :=
  e.s+j < a+m ∧ e.u+j < d ∧ e.y+1 = a ∧ e.v+2 ≤ d

theorem second_mem (P : Coeff a d j) (m : ℕ) :
    second P m ∈ spanOf (shiftBox a d j m) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro l hl
  split
  · apply Submodule.smul_mem
    apply mon_mem
    have := mem_range.mp hl
    have ha := i.1.isLt
    simp only [shiftBox,shifted]
    omega
  exact Submodule.zero_mem _

theorem second_zero (P : Coeff a d j) : second P 0 = Y a d j (atOrder P 0) := by
  rw [second,Y,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  simp [part,shifted,atOrder,yp]
  split
  · rw [show d-1-(i.2.2.val-a) = a+d-1-i.2.2.val by omega]
  rfl

theorem edge_zero (P : Coeff a d j) : edge P 0 = 0 := by
  apply sum_eq_zero
  intro i _
  rw [edgePart,if_neg (by omega)]

#print axioms second_mem
#print axioms second_zero
end
end Harborth.TwoEven47.Positive
