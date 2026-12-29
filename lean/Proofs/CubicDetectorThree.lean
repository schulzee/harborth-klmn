import CubicDetector
import CubicValDefs
import ConvexDetector

namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset Seven
noncomputable section
variable {K : Type} [Field K] [CharP K 2]
set_option maxHeartbeats 1400000

lemma detector_three {u : Fin 8 → K} (hu : Function.Injective u) (ind : SixColumn.Independent u)
    (T : Tournament (Fin 8)) {k : Tri K 8} (s : Tri.Sym k)
    (cap : ∀ i j, k i j ≠ 0 → i.val+j.val ≤ 4)
    (z : ∀ p q : ℕ, p+q ≤ 6 → test3 u T k p q = 0) : k = 0 := by
  let f : Tri K 8 := fun i j => ∑ p, ∑ q, k p q *
    (Tri.single (n:=8) (p.val+2) q.val i j + Tri.single p.val (q.val+2) i j)
  have fs : Tri.Sym f := by
    intro i j
    unfold f
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [s q p]
    simp only [Tri.single,and_comm,add_comm]
  have fb : Tri.Bound f := by
    intro i j ne
    by_contra bad
    apply ne
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    by_cases h : k p q = 0
    · simp [h]
    have d := cap p q h
    simp only [Tri.single,if_neg (show ¬(i.val = p.val+2 ∧ j.val = q.val) by omega),
      if_neg (show ¬(i.val = p.val ∧ j.val = q.val+2) by omega),add_zero,mul_zero]
  have fv (x y : K) : Tri.value f x y = (x-y)^2 * Tri.value k x y := by
    simp only [Tri.value,f,sum_mul]
    rw [Tri.interchange]
    simp only [mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases h : k p q = 0
    · simp [h]
    have d := cap p q h
    trans k p q * (Tri.value (Tri.single (n:=8) (p.val+2) q.val) x y +
      Tri.value (Tri.single (n:=8) p.val (q.val+2)) x y)
    · simp only [Tri.value,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [Tri.single_val (by omega) (by omega),Tri.single_val (by omega) (by omega),
      CharTwo.sub_eq_add,CharTwo.add_sq,pow_add,pow_add]
    ring

  have zero : f = 0 := by
    refine Convex.triangular (d:=4) (c:=8) T (by decide) hu ind fs fb
      (fun i j _ => ⟨i.isLt,j.isLt⟩) ?_
    intro p q _ _ h
    rw [show Tri.value f = _ from funext fun x => funext (fv x)]
    exact z p q (by omega)
  have off (i j) (ne : j ≠ i) : Tri.value k (u i) (u j) = 0 := by
    have a := (fv (u i) (u j)).symm
    rw [zero] at a
    exact (mul_eq_zero.mp (show (u i-u j)^2 * Tri.value k (u i) (u j) = 0 by
      rw [a]; simp [Tri.value])).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (hu.ne ne.symm)))
  apply tri_zero hu
  intro i j
  by_cases ne : j = i
  · subst j
    have w : Tri.Width 5 k := fun p q h => by have := cap p q h; omega
    have e := (tri_box hu s w).1 i 0 (by decide)
    simp only [SixColumn.M,pow_zero,mul_one] at e
    rw [sum_eq_single_of_mem i (mem_univ _)] at e
    · exact (mul_eq_zero.mp e).resolve_left (lagrangeWeight_ne_zero hu i)
    · intro j _ h
      rw [off i j h,mul_zero]
  exact off i j ne

#print axioms detector_three
end
end Harborth.BasePaper.Spoke.Cubic

