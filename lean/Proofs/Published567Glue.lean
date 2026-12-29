import Published567Corridor

/-! §2. Join a polygonal connector to two disjoint straight exits.
The open corridor may overlap both exits. Trim to contacts with the
connector, retaining the outer parts of the exits. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {a b x y : Point} {L R S U : Set Point}

namespace Polygon

lemma reverse (h : Polygon x y S) : Polygon y x S := by
  induction h with
  | straight ne => rw [segment_symm]; exact .straight ne.symm
  | join _ _ only left right =>
    rw [Set.union_comm]
    exact right.join left fun p hp hq => only p hq hp

/-- Each adjacent pair shares only its prescribed common endpoint.
The two nonadjacent pieces must also be disjoint. -/
theorem glue (left : Polygon a x L) (middle : Polygon x y S) (right : Polygon y b R)
    (apart : Disjoint L R) (first : Disjoint (L \ {x}) (S \ {x}))
    (last : Disjoint (S \ {y}) (R \ {y})) : Polygon a b ((L ∪ S) ∪ R) := by
  refine (left.join middle ?_).join right ?_
  · exact fun z l s => by_contra fun ne => Set.disjoint_left.mp first ⟨l,ne⟩ ⟨s,ne⟩
  · rintro z (l|s) r
    · exact (Set.disjoint_left.mp apart l r).elim
    exact by_contra fun ne => Set.disjoint_left.mp last ⟨s,ne⟩ ⟨r,ne⟩

/-- The initial piece of an exit from a to x meets the trimmed connector
only at its new endpoint. Minimize distance from a over all contacts. -/
theorem trim (h : Polygon y x S) (off : a ∉ S) (far : y ∉ _root_.segment ℝ a x) :
    ∃ w ∈ S ∩ _root_.segment ℝ a x, ∃ T ⊆ S, Polygon y w T ∧
      Disjoint (_root_.segment ℝ a w \ {w}) (T \ {w}) := by
  have comp : IsCompact S := by
    obtain ⟨p,_,rfl⟩ := h.path
    exact isCompact_range p.continuous
  have seg : IsCompact (_root_.segment ℝ a x) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨w,⟨hw,hs⟩,mn⟩ := (comp.inter seg).exists_isMinOn
    ⟨x,h.ends.2,right_mem_segment ℝ _ _⟩ (continuous_id.dist continuous_const |>.continuousOn
      : ContinuousOn (fun t => dist t a) _)
  obtain ⟨T,sub,p⟩ := h.cut hw (show y ≠ w from fun e => far (e.symm ▸ hs))
  refine ⟨w,⟨hw,hs⟩,T,sub,p,Set.disjoint_left.mpr ?_⟩
  rintro t ⟨ht,ne⟩ ⟨hit,_⟩
  have bound : dist w a ≤ dist t a :=
    mn ⟨sub hit,(convex_segment a x).segment_subset (left_mem_segment ℝ _ _) hs ht⟩
  exact ne (Harborth.Arc.spoke_hits (dist_pos.mpr (show w ≠ a from fun e => off (e ▸ hw))) rfl ht bound)

end Polygon

theorem bridge (op : IsOpen U) (p : _root_.Path x y) (inside : Set.range p ⊆ U)
    (ha : a ∉ U) (hb : b ∉ U) (apart : Disjoint (_root_.segment ℝ a x) (_root_.segment ℝ b y)) :
    ∃ u ∈ U ∩ _root_.segment ℝ a x, ∃ v ∈ U ∩ _root_.segment ℝ b y,
      ∃ T ⊆ U, Polygon u v T ∧
        Disjoint (_root_.segment ℝ a u \ {u}) (T \ {u}) ∧
        Disjoint (T \ {v}) (_root_.segment ℝ v b \ {v}) ∧
        Polygon a b ((_root_.segment ℝ a u ∪ T) ∪ _root_.segment ℝ v b) := by
  have lx := right_mem_segment ℝ a x
  have ry := right_mem_segment ℝ b y
  have far := Set.disjoint_left.mp apart lx
  have ne : x ≠ y := fun e => far (e.symm ▸ ry)
  obtain ⟨S,sub,P⟩ := corridor op p inside ne
  obtain ⟨v,⟨vs,vr⟩,F,fs,pv,vf⟩ := P.trim (fun h => hb (sub h)) far
  obtain ⟨u,⟨uf,ul⟩,T,tf,pu,ut⟩ := pv.reverse.trim (fun h => ha (sub (fs h)))
    (Set.disjoint_right.mp apart vr)
  have uv := sub (fs uf)
  have vv := sub vs
  have vt : Disjoint (T \ {v}) (_root_.segment ℝ v b \ {v}) := by
    rw [segment_symm]
    exact vf.symm.mono_left (Set.sdiff_subset_sdiff_left tf)
  refine ⟨u,⟨uv,ul⟩,v,⟨vv,vr⟩,T,tf.trans (fs.trans sub),pu.reverse,ut,vt,?_⟩
  have au : a ≠ u := fun e => ha (e.symm ▸ uv)
  have vb : v ≠ b := fun e => hb (e ▸ vv)
  apply Polygon.glue (.straight au) pu.reverse (.straight vb) _ ut vt
  exact apart.mono ((convex_segment a x).segment_subset (left_mem_segment ℝ _ _) ul)
    ((convex_segment b y).segment_subset vr (left_mem_segment ℝ _ _))

#print axioms Polygon.glue
#print axioms bridge
end
end Harborth.Arc.Disks
