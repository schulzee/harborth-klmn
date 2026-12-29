import SplitAllProjection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Card 142 §3. A nonsingular sum of rank-one matrices has a nonsingular
subsum with at most as many terms as rows. Group the determinant expansion
by the set of cells used, then induct on subsets. -/
namespace Harborth.SplitAll.Select
open Finset Matrix
noncomputable section
variable {K ι E : Type} [Field K] [Fintype ι] [DecidableEq ι] [DecidableEq E]
set_option maxHeartbeats 1800000

lemma sparse {F : Type} [DecidableEq F] (S : Finset E) (all : Finset F)
    (support : F → Finset E) (d : ℕ) (small : ∀ f, (support f).card ≤ d) (w : F → K)
    (h : ∀ T ⊆ S, T.card ≤ d → ∑ f ∈ all with support f ⊆ T, w f = 0) :
    ∑ f ∈ all with support f ⊆ S, w f = 0 := by
  let v (T : Finset E) := ∑ f ∈ all with support f = T, w f
  have eq (U : Finset E) : (∑ f ∈ all with support f ⊆ U, w f) = ∑ T ∈ U.powerset, v T := by
    have sub : ∀ f ∈ all.filter (fun f => support f ⊆ U), support f ∈ U.powerset :=
      fun _ hf => mem_powerset.mpr (mem_filter.mp hf).2
    rw [← sum_fiberwise_of_maps_to sub w]
    refine sum_congr rfl fun T hT => ?_
    unfold v
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.symm ▸ mem_powerset.mp hT⟩,e.2⟩⟩
  have zero (U : Finset E) (su : U ⊆ S) : v U = 0 := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases le : U.card ≤ d
      · have z := h U su le
        rw [eq,sum_eq_single_of_mem U (mem_powerset.mpr (Subset.refl _))] at z
        · exact z
        intro T ht ne
        have sub := mem_powerset.mp ht
        exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) (sub.trans su)
      refine sum_eq_zero fun f hf => ?_
      have h := (mem_filter.mp hf).2
      have := small f
      rw [h] at this
      contradiction
  rw [eq]
  exact sum_eq_zero fun _ e => zero _ (mem_powerset.mp e)

def mat (A : ι → ι → E → K) (S : Finset E) : Matrix ι ι K :=
  Matrix.of fun i j => ∑ e ∈ S, A i j e

theorem select (A : ι → ι → E → K) (S : Finset E) (h : (mat A S).det ≠ 0) :
    ∃ T ⊆ S, T.card ≤ Fintype.card ι ∧ (mat A T).det ≠ 0 := by
  classical
  let F := Equiv.Perm ι × (ι → ↥S)
  let support (f : F) := univ.image (fun i => (f.2 i).val)
  let w (f : F) := ((Equiv.Perm.sign f.1 : ℤ) : K) * ∏ i, A (f.1 i) i (f.2 i)
  have eq (T : Finset E) (ht : T ⊆ S) :
      (mat A T).det = ∑ f ∈ univ with support f ⊆ T, w f := by
    have term (i j) : (mat A T) i j = ∑ e : ↥S, if e.val ∈ T then A i j e else 0 := by
      rw [show (mat A T) i j = ∑ e ∈ T, A i j e from rfl,
        Finset.univ_eq_attach, Finset.sum_attach S (fun e => if e ∈ T then A i j e else 0), ← sum_filter, show S.filter (· ∈ T) = T from by ext e; simp; exact fun h => ht h]
    simp only [det_apply',term,prod_univ_sum,Fintype.piFinset_univ,mul_sum]
    rw [sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun f _ => ?_
    simp only [w,support,image_subset_iff,mem_univ,true_implies]
    split
    next e => simp only [if_pos (e _)]
    next e =>
      push Not at e
      obtain ⟨i,hi⟩ := e
      rw [prod_eq_zero (mem_univ i) (if_neg hi),mul_zero]
  by_contra! bad
  apply h
  rw [eq S (Subset.refl _)]
  apply sparse S univ support (Fintype.card ι) (fun f => card_image_le.trans (by simp)) w
  intro T ht le
  rw [← eq T ht]
  exact bad T ht le
#print axioms select
end
end Harborth.SplitAll.Select
