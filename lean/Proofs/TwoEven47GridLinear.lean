import TwoEven47GridRegular
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def rawLin (a d j i : ℕ) : Coeff a d j →ₗ[K a d] Slot a d where
  toFun P := raw P i
  map_add' := by
    intro P Q
    have e : atOrder (P+Q) (j-i) = atOrder P (j-i) + atOrder Q (j-i) := by
      funext; simp [atOrder]
    unfold raw kappa first
    rw [e,map_add,add_add_add_comm (X a d j _) (second P _) (X a d j _) (second Q _)]
    congr 1
    simp only [second,part,Pi.add_apply,Polynomial.coeff_add,add_smul,← sum_add_distrib]
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro l _
    split <;> simp
  map_smul' := by
    intro c P
    have e : atOrder (c • P) (j-i) = c • atOrder P (j-i) := by funext; simp [atOrder]
    unfold raw kappa first
    rw [e,map_smul,RingHom.id_apply,smul_add]
    congr 1
    simp only [second,part,Pi.smul_apply,Polynomial.coeff_smul,smul_eq_mul,mul_smul,smul_sum]
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro l _
    split <;> simp

#print axioms rawLin
end
end Harborth.TwoEven47.Positive
