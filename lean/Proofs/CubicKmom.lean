import SpokeExtractBox
import EvenStageTri
import EvenStageDelete

/-! §6. The common-row trace has degree at most eight in the row node.
After weighted summation one can cancel the common square off the
diagonal, then interpolate both column variables. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.Paper1 Harborth.EvenStage Harborth.ParallelSmallOdd Finset
noncomputable section
variable {K : Type} [Field K]

lemma kmom_trace_moment (D : Data K 11 8) (J : Extract.Box K 7 8)
    (s : Extract.Support 5 4 3 J) (x y : K) :
    ∑ a, lagrangeWeight D.x a * D.x a * Extract.val J x (D.x a) y (D.x a) = 0 := by
  simp only [Extract.val,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun g _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun h _ => ?_
  by_cases z : J f g e h = 0
  · simp [z]
  have cap := (s f g e h z).1
  unfold caps at cap
  have le : e.val+h.val+1 ≤ 9 := by omega
  have van : (∑ a, lagrangeWeight D.x a * D.x a^(e.val+h.val+1)) = 0 := by
    simpa using sum_lagrange_eq_zero D.hx (by decide) (P:=Polynomial.X^(e.val+h.val+1))
      (by rw [Polynomial.natDegree_X_pow]; exact le)
  rw [← zero_mul (J f g e h * x^f.val * y^g.val),← van,sum_mul]
  exact sum_congr rfl fun a _ => by rw [pow_add,pow_add]; ring

theorem kmom [Infinite K] (D : Data K 11 8) (J : Extract.Box K 7 8)
    (s : Extract.Support 5 4 3 J) (k : Fin 11 → EvenStage.Tri K 8)
    (fac : ∀ a x y, Extract.val J x (D.x a) y (D.x a) = (x-y)^2 * EvenStage.Tri.value (k a) x y) :
    ∀ i j, (∑ a, lagrangeWeight D.x a * D.x a * k a i j) = 0 := by
  let c (i j : Fin 8) := ∑ a, lagrangeWeight D.x a * D.x a * k a i j
  have ev (x y : K) (ne : x ≠ y) : series (fun i => series (c i) y) x = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr ne))
    refine Eq.trans ?_ (kmom_trace_moment D J s x y)
    simp only [series,c,smul_eq_mul,mul_sum,fac,EvenStage.Tri.value]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
  have line (y : K) (i : Fin 8) : series (c i) y = 0 := by
    let _ : Infinite (↥({y}ᶜ : Set K)) := (Set.finite_singleton y).infinite_compl.to_subtype
    let u := Infinite.natEmbedding (↥({y}ᶜ : Set K))
    let g : Fin 8 → K := fun i => (u i.val).val
    have hg : Function.Injective g := fun _ _ h => Fin.ext (u.injective (Subtype.ext h))
    exact series_inj hg le_rfl (c:=fun j => series (c j) y)
      (fun i => ev _ _ (u i.val).property) i
  exact fun i => series_inj D.hu le_rfl (c:=c i) (fun j => line _ i)

#print axioms kmom
end
end Harborth.BasePaper.Spoke.Cubic
