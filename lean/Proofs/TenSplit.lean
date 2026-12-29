import TenDefs
import EvenStageTri

/-! Horizontal and vertical pieces of the path pairing. -/
namespace Harborth.EvenStage.Ten
open Finset OrderOne.Shift Harborth.Paper1
noncomputable section
variable {K : Type} [Field K]

variable [CharP K 2]
lemma split_path (D : Data K 9 10) (r : Row) (t : Col) (W : Func K) :
    D.quad (lift D.matrix (root r t)) W =
    HH D r t (fun s v y => ∑ i, lagrangeWeight D.u i * W (D.u i) s v y) +
    VV D r (fun u v y => ∑ p, lagrangeWeight D.x p * W u (D.x p) v y) := by
  have mask (p q : Row) (j : Col) :
      D.matrix p t q j - D.matrix r t q j =
        if hmask D r t p j q then 1 else 0 := by
    unfold Data.matrix hmask
    cases D.bit p t q j <;> cases D.bit r t q j <;> simp [CharTwo.sub_eq_add]
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,lift_root,mask,
    HH,VV,mul_sum,mul_add,add_mul,sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  · rw [Tri.interchange]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by unfold Data.matrix vmask;ring

#print axioms split_path

end
end Harborth.EvenStage.Ten
