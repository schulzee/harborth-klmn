import Published567Bands
import Published567VertexLines
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Filter Topology Dart

variable {l m n : ℕ}

def LocalLines (D : Ordinary l m n) : Prop :=
  ∀ e (i : D.Label e), ∃ V : Set Point, IsOpen V ∧ D.arc e i.val ∈ V ∧
    ∃ a b : Point, ∀ x ∈ V, x ∈ Set.range (D.arc e) → x ∈ _root_.segment ℝ a b

theorem local_lines (D : Ordinary l m n)
    (axis : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, Nonempty (Axis (D.arc e) (D.arc d) z)) :
    ∃ (F : Ordinary l m n) (φ : Point ≃ Point), F.pos = D.pos ∧ F.cost = D.cost ∧
      (∀ e d, e ≠ d → F.meetings e d = φ '' D.meetings e d) ∧ F.LocalLines := by
  obtain ⟨r,t,p,_,F,φ,pos,cost,germ,meet,straight⟩ :=
    D.vertices_and_meetings axis (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨F,φ,pos,cost,meet,?_⟩
  intro e i
  by_cases ep : i.val = 0 ∨ i.val = 1
  · exact vertex_lines p pos germ e i.val ep
  obtain ⟨d,ne,hit⟩ := (i.property.resolve_left (fun h => ep (.inl h))).resolve_left
    (fun h => ep (.inr h))
  have nv : F.arc e i.val ∉ Set.range F.pos := by
    rintro ⟨v,hv⟩
    by_cases a : v = (ends e).1
    · subst v
      exact ep (.inl (F.simple e (hv.symm.trans (F.start e).symm)))
    by_cases b : v = (ends e).2
    · subst v
      exact ep (.inr (F.simple e (hv.symm.trans (F.finish e).symm)))
    exact F.noVertex e v a b ⟨i.val,hv.symm⟩
  obtain ⟨a,b,c,d',_,near⟩ := straight e d ne _ ⟨⟨⟨i.val,rfl⟩,hit⟩,nv⟩
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp near
  exact ⟨V,op,mem,a,b,fun _ hx => (sub hx).1.mp⟩

#print axioms local_lines
end Harborth.TripArc.Ordinary
