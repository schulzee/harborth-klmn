import Published567RadialPaths

/-! §2. Nondegenerate simple polygonal arcs. Extend a chain by a segment
and erase any loops at the last point of contact with the existing chain.
Vertical segments and overlapping segments are allowed in the input. -/
namespace Harborth.Arc.Disks
open Harborth.Upper Harborth.EvenStage.RealTierGeometry
noncomputable section

inductive Polygon : Point → Point → Set Point → Prop
  | straight {x y : Point} (ne : x ≠ y) : Polygon x y (_root_.segment ℝ x y)
  | join {x y z : Point} {S T : Set Point} (a : Polygon x y S) (b : Polygon y z T)
      (only : ∀ p ∈ S, p ∈ T → p = y) : Polygon x z (S ∪ T)

namespace Polygon
variable {x y z : Point} {S T : Set Point}

theorem path (h : Polygon x y S) : Collar.Arc x y S := by
  induction h with
  | straight ne => exact line ne
  | join a b only left right => exact left.trans right only

theorem ends (h : Polygon x y S) : x ∈ S ∧ y ∈ S := by
  obtain ⟨p,_,rfl⟩ := h.path
  exact ⟨⟨0,p.source⟩,⟨1,p.target⟩⟩

theorem cut (h : Polygon x y S) (hz : z ∈ S) (ne : x ≠ z) :
    ∃ R ⊆ S, Polygon x z R := by
  induction h with
  | @straight x y _ =>
    exact ⟨_,(convex_segment x y).segment_subset (left_mem_segment ℝ x y) hz,.straight ne⟩
  | @join x y w A B a b only ih jh =>
    by_cases ha : z ∈ A
    · obtain ⟨R,sub,p⟩ := ih ha ne
      exact ⟨R,sub.trans Set.subset_union_left,p⟩
    have ny : y ≠ z := by rintro rfl; exact ha a.ends.2
    obtain ⟨R,sub,p⟩ := jh (hz.resolve_left ha) ny
    exact ⟨A ∪ R,Set.union_subset_union (Set.Subset.refl _) sub,
      a.join p fun t ht u => only t ht (sub u)⟩

theorem extend (h : Polygon x y S) (ne : x ≠ z) :
    ∃ R ⊆ S ∪ _root_.segment ℝ y z, Polygon x z R := by
  by_cases hz : z ∈ S
  · obtain ⟨R,sub,p⟩ := h.cut hz ne
    exact ⟨R,sub.trans Set.subset_union_left,p⟩
  have compact : IsCompact S := by
    obtain ⟨p,_,rfl⟩ := h.path
    exact isCompact_range p.continuous
  have seg : IsCompact (_root_.segment ℝ y z) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨w,⟨hw,hs⟩,mn⟩ := (compact.inter seg).exists_isMinOn
    ⟨y,h.ends.2,left_mem_segment ℝ _ _⟩ (continuous_id.dist continuous_const |>.continuousOn
      : ContinuousOn (fun t => dist t z) _)
  have wz : w ≠ z := fun e => hz (e ▸ hw)
  have sub : _root_.segment ℝ w z ⊆ _root_.segment ℝ y z :=
    (convex_segment y z).segment_subset hs (right_mem_segment ℝ _ _)
  by_cases eq : x = w
  · subst w; exact ⟨_,sub.trans Set.subset_union_right,.straight ne⟩
  obtain ⟨R,rs,p⟩ := h.cut hw eq
  refine ⟨_,Set.union_subset_union rs sub,p.join (.straight wz) ?_⟩
  intro t ht hit
  have ge : dist w z ≤ dist t z := mn ⟨rs ht,sub hit⟩
  rw [segment_symm] at hit
  exact Harborth.Arc.spoke_hits (dist_pos.mpr wz) rfl hit ge

#print axioms path
#print axioms extend
end Polygon
end
end Harborth.Arc.Disks
