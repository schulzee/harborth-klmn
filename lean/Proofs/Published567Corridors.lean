import Published567Glue

/-! §2. Uniform open corridors for finitely many disjoint compact sets.
Take closed thickenings small enough that even their boundaries are
separated from other corridors, protected pieces and forbidden regions. -/
namespace Harborth.Arc.Disks
open Harborth.Upper Filter Topology Metric
noncomputable section
variable {I X : Type} [Finite I] [MetricSpace X]

theorem uniform_corridors {S U K : I → Set X} (compact : ∀ i, IsCompact (S i))
    (apart : Pairwise fun i j => Disjoint (S i) (S j))
    (op : ∀ i, IsOpen (U i)) (inside : ∀ i, S i ⊆ U i)
    (closed : ∀ i, IsClosed (K i)) (clear : ∀ i, Disjoint (S i) (K i)) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ i, cthickening δ (S i) ⊆ U i ∧ Disjoint (cthickening δ (S i)) (cthickening δ (K i))) ∧
      Pairwise fun i j => Disjoint (cthickening δ (S i)) (cthickening δ (S j)) := by
  have safe : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, cthickening δ (S i) ⊆ U i ∧
      Disjoint (cthickening δ (S i)) (cthickening δ (K i)) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨a,ha,sub⟩ := (compact i).exists_cthickening_subset_open (op i) (inside i)
    obtain ⟨b,hb,dis⟩ := (clear i).exists_cthickenings (compact i) (closed i)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with δ h k
    exact ⟨(cthickening_mono (le_of_lt h) _).trans sub,
      dis.mono (cthickening_mono (le_of_lt k) _) (cthickening_mono (le_of_lt k) _)⟩
  have sep : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      Disjoint (cthickening δ (S i)) (cthickening δ (S j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    obtain ⟨a,ha,dis⟩ := (apart e).exists_cthickenings (compact i) (compact j).isClosed
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with δ h _
    exact dis.mono (cthickening_mono (le_of_lt h) _) (cthickening_mono (le_of_lt h) _)
  obtain ⟨δ,positive,h,k⟩ := (eventually_mem_nhdsWithin.and (safe.and sep)).exists
  exact ⟨δ,positive,h,fun i j => k i j⟩

theorem corridors {S U K : I → Set X} (compact : ∀ i, IsCompact (S i))
    (apart : Pairwise fun i j => Disjoint (S i) (S j))
    (op : ∀ i, IsOpen (U i)) (inside : ∀ i, S i ⊆ U i)
    (closed : ∀ i, IsClosed (K i)) (clear : ∀ i, Disjoint (S i) (K i)) :
    ∃ V : I → Set X, (∀ i, IsOpen (V i) ∧ S i ⊆ V i ∧ closure (V i) ⊆ U i ∧
      Disjoint (closure (V i)) (K i)) ∧
      Pairwise fun i j => Disjoint (closure (V i)) (closure (V j)) := by
  obtain ⟨δ,pos,safe,sep⟩ := uniform_corridors compact apart op inside closed clear
  have sub (i) := closure_thickening_subset_cthickening δ (S i)
  exact ⟨fun i => thickening δ (S i),fun i =>
    ⟨isOpen_thickening,self_subset_thickening pos _,(sub i).trans (safe i).1,
      (safe i).2.mono (sub i) (self_subset_cthickening _)⟩,
    fun i j ne => (sep ne).mono (sub i) (sub j)⟩

#print axioms uniform_corridors
#print axioms corridors
end
end Harborth.Arc.Disks
