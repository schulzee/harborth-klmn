import Published567CorridorJoinStep

/-! Induct on a finite set containing all meetings that are not yet
straight. A moved meeting never needs another replacement. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Filter Topology
variable {l m n : ℕ} {D : Ordinary l m n}

theorem chord_iteration {S : Set Point} (fin : S.Finite)
    (done : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, z ∉ S → D.Straight e d z) :
    ∃ E : Ordinary l m n, E.pos = D.pos ∧ E.cost ≤ D.cost ∧
      (∀ v, D.SameNear E (D.pos v)) ∧
      ∀ e d, e ≠ d → ∀ z ∈ E.meetings e d, E.Straight e d z := by
  classical
  induction S, fin using Set.Finite.induction_on generalizing D with
  | empty =>
    exact ⟨D,rfl,le_rfl,fun _ => Eventually.of_forall fun _ _ => Iff.rfl,
      fun e d ne z h => done e d ne z h (Set.notMem_empty _)⟩
  | @insert c S off _ ih =>
    by_cases h : ∃ e d, e ≠ d ∧ c ∈ D.meetings e d
    · obtain ⟨e,d,ne,hc⟩ := h
      obtain ⟨E,pos,le,vertex,step⟩ := chord_step ne hc
      have ready (i j) (ij : i ≠ j) (z) (hit : z ∈ E.meetings i j) (notin : z ∉ S) :
          E.Straight i j z := by
        rcases step i j ij z hit with st|⟨nc,old,near⟩
        · exact st
        exact near.straight (done i j ij z old (by simp [nc,notin]))
      obtain ⟨F,pf,lf,vf,straight⟩ := ih ready
      refine ⟨F,pf.trans pos,lf.trans le,?_,straight⟩
      intro v
      have hv := vf v
      rw [pos] at hv
      filter_upwards [vertex v,hv] with x old new i
      exact (new i).trans (old i)
    apply ih
    intro e d ne z hit notin
    have nc : z ≠ c := by rintro rfl; exact h ⟨e,d,ne,hit⟩
    exact done e d ne z hit (by simp [nc,notin])

theorem straighten_all (D : Ordinary l m n) :
    ∃ E : Ordinary l m n, E.pos = D.pos ∧ E.cost ≤ D.cost ∧
      (∀ v, D.SameNear E (D.pos v)) ∧
      ∀ e d, e ≠ d → ∀ z ∈ E.meetings e d, E.Straight e d z := by
  let S := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), D.meetings i j
  have fin : S.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Set.finite_iUnion fun ij => (D.finite i j ij).sdiff
  refine chord_iteration fin ?_
  intro i j ij z hit off
  exact (off (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨ij,hit⟩⟩⟩)).elim

#print axioms chord_iteration
#print axioms straighten_all
end Harborth.TripArc.Ordinary
