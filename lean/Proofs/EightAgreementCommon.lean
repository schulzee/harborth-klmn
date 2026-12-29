import EightAgreementCommonMap
import EightAcross
import ParallelSmallOddSeries

/-! Section 9, common-kernel case. A graph with a repeated slope
contains enough samples to interpolate the whole vector polynomial. -/
namespace Harborth.EvenStage.Eight
open Finset Harborth.ParallelSmallOdd
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [Infinite K] {n : ℕ}

theorem common_kernel (F : Subfield K) (s : I → K) (hs : AlgebraicIndependent F s)
    (T : I → (Fin 2 → K) →ₗ[K] (Fin 6 → K)) (ht : ∀ a v, (∀ i, v i ∈ F) → ∀ j, T a v j ∈ F)
    (P : Fin n → Fin 2 → K) (L : Fin n → Fin 6 → K)
    (eq : ∀ a, T a (∑ i, s a ^ i.val • P i) = ∑ i, s a ^ i.val • L i)
    (S : Finset I) (hS : 2*n ≤ S.card) (r : I) (hr : r ∈ S)
    (v : Fin 2 → K) (ne : v ≠ 0) (com : ∀ a ∈ S, T a v = T r v) :
    ∃ b : I, ∀ a, T b (∑ i, s a ^ i.val • P i) = ∑ i, s a ^ i.val • L i := by
  obtain ⟨f,w,hw,hf⟩ := common_factor F T ht r v ne
  let R (i : Fin n) : Option (Fin 6) → K := fun j => Option.elim j (f (P i)) (L i - T r (P i))
  let A (a : I) := graphMap (w a)
  have coeff (a : I) (ha : a ∈ S) (i : Fin n) : A a (R i) = L i - T a (P i) := by
    change L i - T r (P i) - f (P i) • w a = _
    rw [← hf a (com a ha)]; abel
  have val (a : I) (ha : a ∈ S) : A a (∑ i, s a ^ i.val • R i) = 0 := by
    simp only [map_sum,map_smul,coeff a ha,smul_sub,sum_sub_distrib]
    apply sub_eq_zero.mpr; simpa only [map_sum,map_smul] using (eq a).symm
  have field (a : I) (z : Option (Fin 6) → K) (hz : ∀ i, z i ∈ F) (j) : A a z j ∈ F :=
    F.sub_mem (hz _) (F.mul_mem (hz _) (hw _ _))
  suffices ∃ b ∈ S, ∀ i, A b (R i) = 0 by
    obtain ⟨b,hb,zero⟩ := this
    have e (i) : T b (P i) = L i := (sub_eq_zero.mp ((coeff b hb i).symm.trans (zero i))).symm
    exact ⟨b,fun a => by simp only [map_sum,map_smul,e]⟩
  by_cases h : R = 0
  · exact ⟨r,hr,fun i => by simp [h]⟩
  obtain ⟨b,hb,num⟩ := heavy F s hs A field R h S hS val w
    (fun a _ b _ h => graph_joint _ _ h)
  let U := @Finset.filter I (fun j => w b = w j) (fun _ => Classical.propDecidable _) S
  let e := (Fintype.equivFin U).symm
  have inz := hs.injective.comp (Subtype.val_injective.comp e.injective)
  refine ⟨b,hb,series_inj inz (by simpa [U] using num : n ≤ Fintype.card U)
    (c:=fun i => A b (R i)) ?_⟩
  intro j
  obtain ⟨hj,he⟩ := (@Finset.mem_filter I (fun j => w b = w j) (fun _ => Classical.propDecidable _) _ _).mp (e j).property
  have t := val (e j).val hj
  simpa only [series,map_sum,map_smul,A,he,Function.comp_apply] using t

#print axioms common_kernel
end
end Harborth.EvenStage.Eight
