import CubicMomentDefs
import EvenStageStart
import SpokeExtractBox

/-! The weighted row test is a linear functional on four-variable
functions. On crossing-free data, the two correction terms change
the local tournament exactly by the prescribed switch. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1200000

def corrected (D : Data K 11 8) (η : Fin 11 → Fin 8 → Bool) : Func K →ₗ[K] K :=
  D.quad D.matrix + (correction D η + (correction D η).comp EvenStage.flip)

def weighted (W : Func K) (r t α β : ℕ) : Func K :=
  fun u s v y => (u-v) * W u s v y * (s^r * y^t * u^α * v^β)

lemma quad_weight (D : Data K 11 8) (W : Func K)
    (cross : ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
      W (D.u i) (D.x p) (D.u j) (D.x q) = 0) (r t α β : ℕ) :
    D.quad D.matrix (weighted W r t α β) =
      ∑ p, ∑ i, ∑ j, lagrangeWeight D.x p ^ 2 * lagrangeWeight D.u i *
        lagrangeWeight D.u j * D.matrix p i p j *
        weighted W r t α β (D.u i) (D.x p) (D.u j) (D.x p) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · simp [sq]
  intro q _ ne
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases e : i = j
  · simp [weighted,e]
  by_cases b : D.bit p i q j = true
  · simp [weighted,cross p i q j ne.symm e b]
  simp [Data.matrix,b]

lemma corrected_weight [CharP K 2] (D : Data K 11 8) (adj : Adjacency D.matrix)
    (η : Fin 11 → Fin 8 → Bool) (W : Func K)
    (cross : ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
      W (D.u i) (D.x p) (D.u j) (D.x q) = 0) (r t α β : ℕ) :
    corrected D η (weighted W r t α β) =
      ∑ p, lagrangeWeight D.x p ^ 2 * D.x p ^ (r+t) *
        EvenStage.response (switched (D.tournaments adj p) (η p)) D.u
          (fun u v => W u (D.x p) v (D.x p)) α β := by
  simp only [corrected,LinearMap.add_apply,LinearMap.comp_apply,quad_weight D W cross,
    correction,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [EvenStage.response,mul_sum,lagWt_eq_lagrangeWeight,switched_entry]
  conv_lhs => rhs; lhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [weighted,e,EvenStage.flip]
  have ht : tourEntry (K:=K) ((D.tournaments adj p).adj i j) = D.matrix p i p j := by
    simp only [Data.tournaments,if_neg e,Data.matrix]; split <;> simp
  rw [ht,pow_add]
  simp only [EvenStage.flip,LinearMap.coe_mk,AddHom.coe_mk,weighted]
  ring

#print axioms corrected_weight
end
end Harborth.BasePaper.Spoke.Cubic
