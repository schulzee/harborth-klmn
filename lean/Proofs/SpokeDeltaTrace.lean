import SpokeDeltaPrimitive
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000
open Harborth.ParallelSmallOdd Harborth.Paper1
variable (φ : K →+* Fr K) {z : Fr K} {U V : Tensor K a d}


lemma trace_coeff [Infinite K] (h : ∀ r s, ev _ r s (sample U r s) = 0) (e f : ℕ) :
    ∑ p, ∑ q, ∑ i, ∑ j, (if p.val+i.val = e ∧ q.val+j.val = f then U p q i j else 0) = 0 := by
  have first (s : K) :
      (∑ p, ∑ q, ∑ i, ∑ j, C (U p q i j * s^(q.val+j.val)) * X^(p.val+i.val)) = 0 := by
    apply Polynomial.funext
    intro r
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Polynomial.eval_zero]
    rw [← h r s,expand]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => ?_
    rw [pow_add,pow_add]; ring
  have second : (∑ p, ∑ q, ∑ i, ∑ j,
      C (if p.val+i.val = e then U p q i j else 0) * X^(q.val+j.val)) = 0 := by
    apply Polynomial.funext
    intro s
    have h' := congrArg (fun t : K[X] => t.coeff e) (first s)
    simpa only [finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero,eval_finsetSum,eval_mul,eval_C,
      eval_pow,eval_X,Polynomial.eval_zero,ite_mul,zero_mul,eq_comm (a:=e)] using h'
  have z' := congrArg (fun t : K[X] => t.coeff f) second
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at z'
  refine Eq.trans ?_ z'
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => ?_
  split_ifs <;> grind

variable {φ}
theorem Prim.corner [Infinite K] (b : Prim φ z U V) (h : ∀ r s, ev _ r s (sample U r s) = 0) :
    V (Fin.last d) (Fin.last d) = 0 := by
  funext e f
  have eq : Red (z * φ (∑ p, ∑ q, ∑ i, ∑ j,
      if p.val+i.val = e.val ∧ q.val+j.val = f.val then U p q i j else 0))
      (∑ p : Fin (d+1), ∑ q : Fin (d+1), ∑ i : Fin (a+1), ∑ j : Fin (a+1), if p.val+i.val = e.val ∧ q.val+j.val = f.val then
        V p.rev q.rev i j * 0^q.val * 0^p.val else 0) := by
    simp only [map_sum,mul_sum]
    refine Red.sum fun p => Red.sum fun q => Red.sum fun i => Red.sum fun j => ?_
    by_cases he : p.val+i.val = e.val ∧ q.val+j.val = f.val
    · rw [if_pos he,if_pos he]
      have t := ((b p q i j).mul (Red.var.pow q.val)).mul (Red.var.pow p.val)
      rw [div_mul_cancel₀ _ (pow_ne_zero _ δ_ne),div_mul_cancel₀ _ (pow_ne_zero _ δ_ne)] at t
      exact t
    · simp [he,Red.zero]
  have w := eq.at_zero (by rw [trace_coeff h,map_zero,mul_zero])
  rw [sum_eq_single_of_mem 0 (mem_univ _)] at w
  · rw [sum_eq_single_of_mem 0 (mem_univ _)] at w
    · simpa [Fin.val_inj,ite_and] using w
    · intro q _ hq
      simp [zero_pow (show q.val ≠ 0 from fun e => hq (Fin.ext e))]
  · intro p _ hp
    simp [zero_pow (show p.val ≠ 0 from fun e => hp (Fin.ext e))]

#print axioms Prim.corner
end
end Harborth.BasePaper.Spoke.NoPole
