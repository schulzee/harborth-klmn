import EightSwitchDefs
import PoleCoefficientsMoments
namespace Harborth.EvenStage.Eight
open Harborth.PoleCoefficients Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}
variable [CharP K 2] (D : Data K (2*m+1) 8)

def correction (t : Fin 8) (z : Fin (2*m+1) → K) : Pairing K (2*m+1) 8 :=
  fun p _ _ j => if j = t then z p else 0

lemma correction_zero (t : Fin 8) (z : Fin (2*m+1) → K) (f e g h : ℕ)
    (low : f+h ≤ 2*m+4) :
    D.quad (correction t z) (fun u s v y => (u+v)*(s+y)*mono f e g h u s v y) = 0 := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,correction,mul_ite,ite_mul,mul_zero,
    zero_mul,sum_ite_eq',mem_univ,if_true]
  apply sum_eq_zero
  intro p _
  let X (q) := lagrangeWeight D.x q * D.x q ^ h * (D.x q - D.x p) * D.x q ^ 0
  let Y (i) := lagrangeWeight D.u i * D.u i ^ f * (D.u i - D.u t) * D.u i ^ 0
  let Z := lagrangeWeight D.x p * lagrangeWeight D.u t * z p * D.x p ^ e * D.u t ^ g
  have hz : (∑ q, X q) * (∑ i, Y i) * Z = 0 := by
    rcases show h+2 < 2*m+1 ∨ f+2 < 8 by omega with he|hf
    · unfold X
      rw [difference_sum D.hx _ _ _ (by omega),if_neg (by omega),zero_mul,zero_mul]
    · unfold Y
      rw [difference_sum D.hu _ _ _ (by omega),if_neg (by omega),mul_zero,zero_mul]
  refine Eq.trans ?_ hz
  simp only [sum_mul,mul_sum,X,Y,Z,mono,pow_zero,CharTwo.sub_eq_add]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => ?_
  ring

#print axioms correction_zero
end
end Harborth.EvenStage.Eight
