import TwoEven47GridTail
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path

def nextPart (P : Coeff a d j) (m : ℕ) (i : Box a d j) : Slot a d :=
  ∑ l ∈ range (m+1), if a+(l+1) < i.2.2.val then
    (P i).coeff (m-l) • mono (shifted i (l+1)) else 0

theorem advance (P : Coeff a d j) (m : ℕ) :
    second P (m+1) = (∑ i, nextPart P m i) + Y a d j (atOrder P (m+1)) := by
  rw [second,Y,LinearMap.sum_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [part,sum_range_succ']
  simp [nextPart,shifted,atOrder,yp]
  split
  · rw [show d-1-(i.2.2.val-a) = a+d-1-i.2.2.val by omega]
  rfl

theorem edge_sum (P : Coeff a d j) (m : ℕ) (i : Box a d j) :
    edgePart P (m+1) i =
      ∑ l ∈ range (m+1), if i.2.2.val = a+(l+1) then
        (P i).coeff (m-l) • mono ⟨i.2.1.val,i.1.val+(l+1),0,a⟩ else 0 := by
  unfold edgePart
  split
  · rw [sum_eq_single_of_mem (i.2.2.val-a-1) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega),show i.2.2.val-a-1+1=i.2.2.val-a by omega,
        show m-(i.2.2.val-a-1)=m+1-(i.2.2.val-a) by omega]
    intro l _ ne
    rw [if_neg (by omega)]
  symm
  apply sum_eq_zero
  intro l hl
  rw [if_neg (by have := mem_range.mp hl; omega)]

theorem move (P : Coeff a d j) (m : ℕ) :
    V a d * (xp a d * second P m) =
      sr a d * (∑ i, nextPart P m i) + powT a d * edge P (m+1) := by
  simp only [second,edge,edge_sum,part,nextPart,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  have ha := i.1.isLt
  rcases lt_trichotomy (i.2.2.val) (a+(l+1)) with g|g|g
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp
  · rw [if_pos (by omega),if_neg (by omega),if_pos g,mul_zero,zero_add]
    funext q p t r
    simp only [xp,V,powT,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mono,shifted]
    rw [show d-1-(i.2.2.val-a)+l=d-1-1 by omega,
      show u (a:=a) t ^ (d-1) = u t ^ (d-1-1) * u t by rw [← pow_succ];congr 1;omega,
      show s (d:=d) r ^ a = s r ^ (a-1)*s r by rw [← pow_succ];congr 1;omega]
    simp only [pow_add,pow_one,pow_zero]
    ring
  rw [if_pos (by omega),if_pos g,if_neg (by omega),mul_zero,add_zero]
  funext q p t r
  simp only [xp,sr,V,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mono,shifted,pow_add,pow_one]
  ring

#print axioms move
end
end Harborth.TwoEven47.Positive
