import ParallelSmallOddDetector
import PencilStars

/-! Test a terminal table by monomials in both orders. -/
namespace Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.BasePaper.Pencil Finset
noncomputable section
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {d : ℕ}

lemma detect {w : Fin (2*d+3) → K} (hw : Function.Injective w)
    (f : Box K (d+1)) (z : ∀ i, ev _ (w i) (w i) f = 0)
    (test : ∀ a b : Fin (d+1), (∑ i, ∑ j, if i < j then
      lagrangeWeight w i * lagrangeWeight w j * ev _ (w i) (w j) f *
        w i ^ a.val * w j ^ b.val else 0) = 0) : f = 0 := by
  obtain ⟨⟨q,c⟩,rfl⟩ := assemble_surj hw f
  have := strip hw z
  subst c
  have hq : q = 0 := by
    apply transitive_detector_nondegenerate (by omega) hw
    intro g
    have e (i j) :
        (if i < j then lagrangeWeight w i * lagrangeWeight w j * (w i-w j) *
          evalBiv q (w i) (w j) * evalBiv g (w j) (w i) else 0) =
        ∑ b, ∑ a, g b a * (if i < j then
          lagrangeWeight w i * lagrangeWeight w j * ev _ (w i) (w j) (assemble K d (q,0)) *
          w i ^ a.val * w j ^ b.val else 0) := by
      by_cases t : i < j
      · simp only [if_pos t,assemble_eval,Pi.zero_apply,zero_mul,sum_const_zero,add_zero]
        unfold evalBiv
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      · simp [t]
    unfold transitiveForm
    simp_rw [e]
    rw [sum_comm]
    conv_lhs => arg 2; ext j; rw [sum_comm]
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    conv_lhs => arg 2; ext j; rw [sum_comm]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    rw [sum_comm]
    simpa only [mul_sum,mul_zero] using congrArg (g b a * ·) (test a b)
  subst q
  exact map_zero _

variable [CharP K 2]

lemma detect_order {w : I → K} (hw : Function.Injective w)
    (f : Box K (d+1)) (z : ∀ i, ev _ (w i) (w i) f = 0)
    (L : I → I → K) (o : Fin (2*d+3) ≃ I)
    (h : ∀ i j, i ≠ j → L (o i) (o j) = if i < j then 1 else 0)
    (test : ∀ a b : Fin (d+1), (∑ i, ∑ j,
      (den w i)⁻¹ * (den w j)⁻¹ * ev _ (w i) (w j) f *
        w i ^ a.val * w j ^ b.val * L i j) = 0) : f = 0 := by
  have eq (i) : (den w (o i))⁻¹ = lagrangeWeight (w ∘ o) i := by
    rw [den_full, ← o.prod_comp]
    unfold lagrangeWeight
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [o.injective.eq_iff,if_true,one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    simp [CharTwo.sub_eq_add, (Finset.mem_erase.mp hj).1]
  apply detect (hw.comp o.injective) f (fun i => z _)
  intro a b
  refine Eq.trans ?_ (test a b)
  rw [← o.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [← o.sum_comp]
  refine sum_congr rfl fun j _ => ?_
  by_cases ij : i = j
  · subst j; simp [z]
  simp only [eq,h i j ij,Function.comp_apply]
  split <;> simp

#print axioms detect_order
end
end Harborth.ParallelSmallOdd
