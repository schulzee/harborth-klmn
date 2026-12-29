import Published567RepeatedGeometryOne

/-! If both straight pairings intersect, transfer the middle of each arc
to the other route and reconnect in both disks. Otherwise straighten
one disk, preserving the old spokes in the other disk. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {x y u v c d : Point} {S T : Set Point} {r s : ℝ}

private lemma chord_in {p q : Point} (a : square c p = r^2) (b : square c q = r^2) (ne : p ≠ q) :
    _root_.segment ℝ p q ⊆ {z | square c z ≤ r^2} := by
  intro z hz
  rcases chord_parts a b ne hz with rfl|rfl|k
  · exact a.le
  · exact b.le
  exact (show square c z < r^2 from k).le

variable (a : DoubleArms x y c d S r s) (b : DoubleArms u v c d T r s)

lemma DoubleArms.exchange (pq : a.p ≠ b.q) (uv : b.u ≠ a.v) :
    Repair x y (disk c r ∪ disk d s) (a.outer ∪ b.M)
      (_root_.segment ℝ a.p b.q ∪ _root_.segment ℝ b.u a.v) := by
  obtain ⟨A,p,h⟩ := a.stitch b (.straight pq) (.straight uv)
  refine repair_of_cover p h (Set.Subset.refl _) ?_ ?_
  · exact Disjoint.union_left (a.outside.mono_left Set.subset_union_left)
      (b.outside.mono_left Set.subset_union_right)
  rintro w ⟨l|h,k⟩
  · rcases chord_parts a.first b.second pq l with rfl|rfl|e
    · exact .inl (.inl a.left.ends.2)
    · exact .inr b.mid.ends.1
    exact (k (.inl e)).elim
  rcases chord_parts b.third a.fourth uv h with rfl|rfl|e
  · exact .inr b.mid.ends.2
  · exact .inl (.inr a.right.ends.1)
  exact (k (.inr e)).elim

theorem repeated_geometry (pr : 0 < r) (ps : 0 < s)
    (pp : a.p ≠ b.p) (pq : a.p ≠ b.q) (qp : a.q ≠ b.p) (qq : a.q ≠ b.q)
    (uu : a.u ≠ b.u) (uv : a.u ≠ b.v) (vu : a.v ≠ b.u) (vv : a.v ≠ b.v) :
    ∃ U A B, (U = disk c r ∨ U = disk d s ∨ U = disk c r ∪ disk d s) ∧
      Polygon x y A ∧ Polygon u v B ∧ Disjoint (A ∩ B) U ∧
      (A \ U ⊆ S ∪ (T \ {u,v})) ∧ (B \ U ⊆ T ∪ (S \ {x,y})) ∧ A ∩ B ⊆ S ∩ T := by
  rcases reconnect_other a.first a.second b.first b.second a.pq b.pq pp pq qp qq with h|h
  · obtain ⟨A,B,k⟩ := single_repair (a.fix_first ps) (b.fix_first ps) h
    exact ⟨_,A,B,.inl rfl,k⟩
  rcases reconnect_other a.third a.fourth b.third b.fourth a.uv b.uv uu uv vu vv with j|j
  · obtain ⟨A,B,k⟩ := single_repair (a.fix_second pr) (b.fix_second pr) j
    exact ⟨_,A,B,.inr (.inl rfl),k⟩
  rw [segment_symm ℝ a.q b.p] at h
  rw [segment_symm ℝ a.v b.u] at j
  have dis : Disjoint (_root_.segment ℝ a.p b.q ∪ _root_.segment ℝ b.u a.v)
      (_root_.segment ℝ b.p a.q ∪ _root_.segment ℝ a.u b.v) :=
    Disjoint.union_left (Disjoint.union_right h (a.apart.mono
      (chord_in a.first b.second pq) (chord_in a.third b.fourth uv)))
      (Disjoint.union_right (a.apart.symm.mono
        (chord_in b.third a.fourth vu.symm) (chord_in b.first a.second qp.symm)) j.symm)
  obtain ⟨A,p,outA,inA⟩ := a.exchange b pq vu.symm
  obtain ⟨B,q,outB,inB⟩ := b.exchange a qp.symm uv
  have apart : Disjoint (A ∩ B) (disk c r ∪ disk d s) :=
    Set.disjoint_left.mpr fun _ h k => Set.disjoint_left.mp dis (inA ⟨h.1,k⟩) (inB ⟨h.2,k⟩)
  refine ⟨_,A,B,.inr (.inr rfl),p,q,apart,
    outA.trans (Set.union_subset_union a.outer_sub b.mid_sub),
    outB.trans (Set.union_subset_union b.outer_sub a.mid_sub),?_⟩
  intro w hw
  have off := Set.disjoint_left.mp apart hw
  rcases outA ⟨hw.1,off⟩ with l|l <;> rcases outB ⟨hw.2,off⟩ with k|k
  · exact ⟨a.outer_sub l,b.outer_sub k⟩
  · exact (Set.disjoint_left.mp a.outer_disjoint l k).elim
  · exact (Set.disjoint_left.mp b.outer_disjoint k l).elim
  exact ⟨(a.mid_sub k).1,(b.mid_sub l).1⟩

#print axioms repeated_geometry
end
end Harborth.Arc.Disks
