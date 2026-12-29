import CubicSecondDivide
import CubicStarTop

/-! The top coefficient after the second division, via the seventh
Lagrange moment at v = 0. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.SixColumn Finset
noncomputable section
variable {K : Type} [Field K] {u : Fin 8 → K}

lemma top_trace (hu : Function.Injective u) (J : Coeff K 5 4 3) (s : K) :
    top J s 0 s = ∑ i, wt u i * ((u i + 0)*EvenStage.eval J (u i) s 0 s) := by
  simp only [EvenStage.eval,top,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← colMoment hu,← colMoment hu]
  simp only [← sum_sub_distrib,mul_sum,alt]
  exact sum_congr rfl fun _ _ => by ring

lemma trace_moment (hu : Function.Injective u) (k : Tri K 8)
    (cap : ∀ i j, k i j ≠ 0 → i.val+j.val ≤ 4) :
    (∑ i, wt u i * ((u i + 0)*((u i - 0)^2 * Tri.value k (u i) 0))) = k 4 0 := by
  have at0 (x) : Tri.value k x 0 = ∑ f, k f 0 * x^f.val := by
    unfold Tri.value
    refine sum_congr rfl fun f _ => ?_
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp
    · intro g _ ne
      rw [zero_pow (show g.val ≠ 0 by omega),mul_zero]
  simp only [at0,mul_sum,sub_zero,add_zero]
  rw [sum_comm]
  have ex (f : Fin 8) :
      (∑ i, wt u i * (u i * (u i ^ 2 * (k f 0 * u i ^ f.val)))) =
        k f 0 * ∑ i, wt u i * u i ^ (f.val + 3) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_eq_single_of_mem 4 (mem_univ _)]
  · rw [ex,wtMoment hu _ (by decide),if_pos (by decide),mul_one]
  intro f _ ne
  rw [ex]
  by_cases z : k f 0 = 0
  · rw [z,zero_mul]
  have h := cap f 0 z
  rw [wtMoment hu _ (by omega),if_neg (by omega),mul_zero]

theorem second_top [Infinite K] {J : Coeff K 5 4 3} {s c : K} {k : Tri K 8}
    (cap : ∀ i j, k i j ≠ 0 → i.val+j.val ≤ 4)
    (eq : ∀ x y, EvenStage.eval J x s y s = (x-y)^2 * Tri.value k x y)
    (top_eq : ∀ v, top J s v s = c*s^3) : k 4 0 = c*s^3 := by
  let v : Fin 8 → K := fun i => Infinite.natEmbedding K i.val
  have hv : Function.Injective v := fun _ _ e => Fin.ext ((Infinite.natEmbedding K).injective e)
  rw [← top_eq 0,top_trace hv,← trace_moment hv k cap]
  simp only [eq]

#print axioms second_top
end
end Harborth.BasePaper.Spoke.Cubic
