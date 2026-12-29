import Published567Corridors

/-! Simultaneously replace the middle paths. Crossings between distinct
new polygons can only occur on their original straight exits. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {I : Type} [Finite I]

def exits (a b x y : Point) := segment ℝ a x ∪ segment ℝ b y

theorem bridge_family (a b x y : I → Point) (p : ∀ i, _root_.Path (x i) (y i))
    (U : I → Set Point) (op : ∀ i, IsOpen (U i)) (inside : ∀ i, Set.range (p i) ⊆ U i)
    (ha : ∀ i, a i ∉ U i) (hb : ∀ i, b i ∉ U i)
    (apart : ∀ i, Disjoint (segment ℝ (a i) (x i)) (segment ℝ (b i) (y i)))
    (sep : Pairwise fun i j => Disjoint (Set.range (p i)) (Set.range (p j)))
    (clear : ∀ i j, i ≠ j → Disjoint (Set.range (p i)) (exits (a j) (b j) (x j) (y j))) :
    ∃ F : I → Set Point, (∀ i, Polygon (a i) (b i) (F i) ∧
      F i ⊆ exits (a i) (b i) (x i) (y i) ∪ U i) ∧
      ∀ i j, i ≠ j → F i ∩ F j ⊆
        exits (a i) (b i) (x i) (y i) ∩ exits (a j) (b j) (x j) (y j) := by
  classical
  let E := fun i => exits (a i) (b i) (x i) (y i)
  let K := fun i => ⋃ j : {j : I // i ≠ j}, E j.val
  have closed (i) : IsClosed (K i) := by
    apply isClosed_iUnion_of_finite
    intro j
    have seg (u v : Point) : IsCompact (segment ℝ u v) := by
      rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
    exact (seg _ _).isClosed.union (seg _ _).isClosed
  have free (i) : Disjoint (Set.range (p i)) (K i) := by
    apply Set.disjoint_left.mpr
    intro z hz hk
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hk
    exact Set.disjoint_left.mp (clear i j.val j.property) hz hj
  obtain ⟨V,hv,dis⟩ := corridors (fun i => isCompact_range (p i).continuous)
    sep op inside closed free
  have sub (i) : V i ⊆ U i := subset_closure.trans (hv i).2.2.1
  have one (i) : ∃ S, Polygon (a i) (b i) S ∧ S ⊆ E i ∪ V i := by
    obtain ⟨u,hu,v,hv',T,ht,_,_,_,poly⟩ := bridge (hv i).1 (p i) (hv i).2.1
      (fun h => ha i (sub i h)) (fun h => hb i (sub i h)) (apart i)
    refine ⟨_,poly,?_⟩
    rintro z ((hl|hm)|hr)
    · exact .inl (.inl ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hu.2 hl))
    · exact .inr (ht hm)
    · exact .inl (.inr ((convex_segment _ _).segment_subset hv'.2 (left_mem_segment ℝ _ _) hr))
  choose F poly loc using one
  have outside {i j : I} (ne : i ≠ j) {z : Point} (hi : z ∈ F i) (hj : z ∈ F j) :
      z ∈ E i := by
    rcases loc i hi with old|vi
    · exact old
    rcases loc j hj with old|vj
    · exact (Set.disjoint_left.mp (hv i).2.2.2 (subset_closure vi)
        (Set.mem_iUnion.mpr ⟨⟨j,ne⟩,old⟩)).elim
    · exact (Set.disjoint_left.mp (dis ne) (subset_closure vi) (subset_closure vj)).elim
  exact ⟨F,fun i => ⟨poly i,(loc i).trans (Set.union_subset_union (Set.Subset.rfl) (sub i))⟩,
    fun _ _ ne _ h => ⟨outside ne h.1 h.2,outside ne.symm h.2 h.1⟩⟩

#print axioms bridge_family
end
end Harborth.Arc.Disks
