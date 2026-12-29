import Published567Iteration

/-! Choose the vertex ports first. The crossing replacements then preserve
the resulting local vertex images and transport all meetings together. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Filter Topology Dart

theorem vertices_and_meetings {l m n : ℕ} (D : Ordinary l m n)
    (axis : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, Nonempty (Axis (D.arc e) (D.arc d) z))
    (s : H l m n → unitInterval) (hs : ∀ i, 0 < s i) :
    ∃ r t, Ports D.half t r ∧ (∀ i, t i < s i) ∧
    ∃ (F : Ordinary l m n) (φ : Point ≃ Point), F.pos = D.pos ∧ F.cost = D.cost ∧
      (∀ v, ∀ᶠ x in 𝓝 (D.pos v), ∀ e, x ∈ Set.range (F.arc e) ↔ x ∈ D.updated t e) ∧
      (∀ e d, e ≠ d → F.meetings e d = φ '' D.meetings e d) ∧
      ∀ e d, e ≠ d → ∀ z ∈ F.meetings e d, F.Straight e d z := by
  obtain ⟨r,t,p,b,E,pos,img,cost,g⟩ := D.vertex_local s hs
  have ax : ∀ e d, e ≠ d → ∀ z ∈ E.meetings e d, Nonempty (Axis (E.arc e) (E.arc d) z) := by
    intro e d ne z hz
    rw [(g e d ne).1] at hz
    obtain ⟨a⟩ := axis e d ne z hz
    exact ((g e d ne).2 z hz).axis a
  obtain ⟨F,φ,pf,cf,vf,mf,sf⟩ := E.all_crossings ax
  refine ⟨r,t,p,b,F,φ,pf.trans pos,cf.trans cost,?_,?_,sf⟩
  · intro v
    rw [← pos]
    filter_upwards [vf v] with x hx e
    rw [← img e]
    exact hx e
  · intro e d ne
    rw [mf e d ne,(g e d ne).1]

#print axioms vertices_and_meetings
end Harborth.TripArc.Ordinary
