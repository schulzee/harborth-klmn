import RibbonGeometry

/-! Count proper intersection pairs with multiplicity before reducing modulo two. -/
namespace Harborth.Ribbon
open scoped Classical

noncomputable def number (ss tt : List Segment) : ℕ :=
  (ss.map fun s => (tt.map fun t => if Segment.Proper s t then 1 else 0).sum).sum

theorem Segment.Proper.reverse {s t : Segment} (h : Segment.Proper s t) :
    Segment.Proper t s := by
  obtain ⟨x, hs, ht, eq, ne⟩ := h
  exact ⟨x, ht, hs, eq.symm, ne.symm⟩

theorem number_symm (ss tt : List Segment) : number ss tt = number tt ss := by
  induction ss with
  | nil => simp [number]
  | cons s ss ih =>
    unfold number at *
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]
    have flip (t : Segment) : Segment.Proper s t ↔ Segment.Proper t s :=
      ⟨Segment.Proper.reverse, Segment.Proper.reverse⟩
    simp_rw [flip]

theorem number_singleton_eq (s t : Segment) :
    number [s] [t] = if Segment.Cross s t then 1 else 0 := by
  simp [number, Segment.cross_iff_proper]

theorem interaction_eq (K : Type) [Field K] [CharP K 2] {ss tt : List Segment}
    (sep : ∀ s ∈ ss, ∀ t ∈ tt, Segment.Separate s t) :
    interaction K ss tt = (number ss tt : K) := by
  simp only [interaction, number, Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro s hs
  simp only [Function.comp_apply, Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro t ht
  simp only [Function.comp_apply]
  rw [Segment.crossing K (sep s hs t ht)]
  simp [Segment.cross_iff_proper]

#print axioms number_symm
#print axioms number_singleton_eq
#print axioms interaction_eq
end Harborth.Ribbon
