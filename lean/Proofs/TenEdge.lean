import TenShape
import EvenTranslateSlice

/-! K567 §10. A translated slice supported between t and M retains
the coefficient at the upper end of its quotient by (X+C X)^t. -/
namespace Harborth.EvenStage.Ten
open Polynomial OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]

lemma edge {m : ℕ} (c : I m → K[X]) (M : I m) (t N : ℕ) (ht : t ≤ M.val)
    (cap : ∀ i, c i ≠ 0 → t ≤ i.val ∧ i.val ≤ M.val)
    (bd : (shiftSlice c Fin.val).natDegree ≤ N) :
    ((shiftSlice c Fin.val).coeff N).coeff (M.val-t) = (X^t * c M).coeff N := by
  let Q := shiftSlice c (fun i => i.val-t)
  have top : (Bivariate.swap Q).coeff (M.val-t) = c M := by
    unfold Q shiftSlice
    simp only [map_sum,map_mul,map_pow,map_add,Bivariate.swap_map_C,Bivariate.swap_X,
      Bivariate.swap_Y,add_comm (C X),finsetSum_coeff,coeff_C_mul]
    change (∑ i, c i * bin K (i.val-t) (M.val-t)) = c M
    rw [Finset.sum_eq_single_of_mem M (Finset.mem_univ _),bin_one,mul_one]
    intro i _ ne
    by_cases z : c i = 0
    · rw [z,zero_mul]
    have := cap i z
    have : i.val ≠ M.val := fun eq => ne (Fin.ext eq)
    rw [bin_zero _ _ (by omega),mul_zero]
  have fac : shiftSlice c Fin.val = (X+C X)^t * Q := by
    unfold Q shiftSlice
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases z : c i = 0
    · simp [z]
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (cap i z).1]
  rw [fac] at bd ⊢
  by_cases z : Q = 0
  · rw [z,map_zero,coeff_zero] at top
    rw [z,← top,mul_zero,mul_zero,coeff_zero,coeff_zero,coeff_zero]
  have deg : ((X+C X : K[X][X])^t).natDegree = t := by
    rw [natDegree_pow,natDegree_X_add_C,mul_one]
  rw [natDegree_mul (pow_ne_zero _ (monic_X_add_C _).ne_zero) z,deg] at bd
  have eq := coeff_mul_add_eq_of_natDegree_le deg.le (show Q.natDegree ≤ N-t by omega)
  rw [Nat.add_sub_of_le (by omega : t ≤ N)] at eq
  rw [eq,show ((X+C X : K[X][X])^t).coeff t = 1 from bin_one t,one_mul,
    ← swap_coeff,top,coeff_X_pow_mul',if_pos (by omega)]

#print axioms edge
end
end Harborth.EvenStage.Ten
