import CountSpaceGeneric
import CountSpaceStep

/-! Card 224, Lemma 1. A projection separates the evaluation rank at a
node from the degree increment inside the complementary subspace. -/
namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module Finset
variable {K ι α : Type} [Field K] [Fintype α]

private lemma projected (V W : Submodule K (α → K)) :
    finrank K (V.map W.mkQ) + finrank K ↥(V ⊓ W) = finrank K V := by
  have h := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq V,
    LinearMap.ker_domRestrict, Submodule.map_comap_eq, Submodule.range_subtype,
    Submodule.ker_mkQ] at h
  exact h

variable [Infinite K] [Fintype ι] (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ)

/-- Only disjointness at the chosen node is needed. -/
theorem project_at (i : ι) (W : Submodule K (α → K)) (disj : Disjoint (U i) W) :
    finrank K ((space y U (h+1)).map (ev (y i))) +
      finrank K ↥(space y U (h+1) ⊓ inside W) + finrank K (space y U h) ≤
    finrank K (space y U (h+1)) + finrank K ↥(space y U h ⊓ inside W) := by
  classical
  let V := space y U (h+1)
  have sub : V.map (ev (y i)) ≤ U i := by
    rintro _ ⟨p,hp,rfl⟩
    exact (mem_space.mp hp).2 i
  have node := projected (V.map (ev (y i))) W
  rw [(disj.mono_left sub).eq_bot,finrank_bot,add_zero] at node
  obtain ⟨z,hz,cmp⟩ := exists_generic V W (y i) (univ.image y)
  rw [node] at cmp
  have away (j : ι) : y j ≠ z := fun e => hz (mem_image.mpr ⟨j,mem_univ j,e⟩)
  have inc : (V ⊓ inside W).map (ev z) ≤ V.map (ev z) ⊓ W := by
    rintro _ ⟨p,⟨hp,hq⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,mem_inside.mp hq z⟩
  have small := Submodule.finrank_mono inc
  have split := projected (V.map (ev z)) W
  have whole := step y U h z away
  have part := step_inside y U h z W away
  unfold V at *
  omega

theorem project (W : ι → Submodule K (α → K)) (disj : ∀ i, Disjoint (U i) (W i)) (i : ι) :
    finrank K ((space y U (h+1)).map (ev (y i))) +
      finrank K ↥(space y U (h+1) ⊓ inside (W i)) + finrank K (space y U h) ≤
    finrank K (space y U (h+1)) + finrank K ↥(space y U h ⊓ inside (W i)) :=
  project_at y U h i (W i) (disj i)

#print axioms project
end Harborth.EvenStage.Positive.Filtration
