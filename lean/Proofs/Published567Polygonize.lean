import Published567Assembly
import Published567BandPolygons
import Published567GapJoin

namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n}

theorem polygonize_lines (lines : D.LocalLines) :
    ∃ E : Ordinary l m n, E.Polygonal ∧ E.pos = D.pos ∧ E.cost = D.cost ∧
      ∀ e d, e ≠ d → E.meetings e d = D.meetings e d := by
  obtain ⟨F,prop,sep⟩ := polygons (D:=D) lines
  let a (e) : D.Label e := ⟨0,.inl rfl⟩
  let b (e) : D.Label e := ⟨1,.inr (.inl rfl)⟩
  refine assemble_pieces F (fun p => (prop p).2) sep ?_ ?_
  · intro e
    rw [← D.start e,← D.finish e]
    exact join_gaps (t:=D.time e) (a:=a e) (b:=b e) (D.simple e) Subtype.val_injective
      (fun p => F ⟨e,p⟩) (fun p => (prop ⟨e,p⟩).1)
      (fun p q ne => sep ⟨e,p⟩ ⟨e,q⟩ (fun h => ne (by simpa using h))) rfl rfl
  · intro e i
    obtain ⟨p,hp⟩ := gap_endpoint (t:=D.time e) (a:=a e) (b:=b e) zero_lt_one i
    apply Set.mem_iUnion.mpr
    refine ⟨p,?_⟩
    rcases hp with h|h
    · rw [← h]; exact (prop ⟨e,p⟩).1.ends.1
    · rw [← h]; exact (prop ⟨e,p⟩).1.ends.2

/-- The final paths have simple polygonal images. The theorem preserves
all pairwise meeting sets up to one permutation, even for incident edges. -/
theorem polygonize (D : Ordinary l m n)
    (axis : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, Nonempty (Axis (D.arc e) (D.arc d) z)) :
    ∃ (E : Ordinary l m n) (φ : Point ≃ Point), E.Polygonal ∧
      E.pos = D.pos ∧ E.cost = D.cost ∧
      ∀ e d, e ≠ d → E.meetings e d = φ '' D.meetings e d := by
  obtain ⟨F,φ,pos,cost,meet,lines⟩ := D.local_lines axis
  obtain ⟨E,poly,p,c,m⟩ := polygonize_lines lines
  exact ⟨E,φ,poly,p.trans pos,c.trans cost,fun e d ne => (m e d ne).trans (meet e d ne)⟩

#print axioms polygonize_lines
#print axioms polygonize
end Harborth.TripArc.Ordinary
