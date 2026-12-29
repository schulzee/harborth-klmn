import Published567Contacts

/-! Isolate a nonvertex meeting inside any prescribed open set. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {c : Point}

theorem isolate_meeting (ne : e ≠ d) (hc : c ∈ D.meetings e d)
    {V : Set Point} (op : IsOpen V) (inside : c ∈ V) :
    ∃ U ⊆ V, Isolated D e d c U := by
  classical
  let I := {i : Edge l m n // i ≠ e ∧ i ≠ d}
  let A := ⋃ i : I, Set.range (D.arc i.val)
  let B := (Set.range (D.arc e) ∩ Set.range (D.arc d)) \ {c}
  have ca : IsClosed A := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.cont i.val)).isClosed
  have cb : IsClosed B := (show B.Finite from (D.finite e d ne).sdiff).isClosed
  have cv := (Set.finite_range D.pos).isClosed
  have out : c ∉ A := by
    intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact D.noTriple e d i.val ne i.property.2.symm i.property.1.symm c hc.2 hc.1.1 hc.1.2 hi
  refine ⟨V ∩ (A ∪ B ∪ Set.range D.pos)ᶜ, Set.inter_subset_left,
    ne, op.inter ((ca.union cb).union cv).isOpen_compl, ⟨inside,?_⟩, ?_, ?_, ?_⟩
  · rintro ((ha|hb)|hv)
    · exact out ha
    · exact hb.2 rfl
    · exact hc.2 hv
  · exact fun v h => h.2 (.inr ⟨v,rfl⟩)
  · intro i ie id
    apply Set.disjoint_left.mpr
    intro x hx hu
    exact hu.2 (.inl (.inl (Set.mem_iUnion.mpr ⟨⟨i,ie,id⟩,hx⟩)))
  · intro x hx
    constructor
    · intro h
      by_contra ng
      exact hx.2 (.inl (.inr ⟨h,ng⟩))
    · rintro rfl
      exact hc.1

#print axioms isolate_meeting
end Harborth.TripArc.Ordinary
