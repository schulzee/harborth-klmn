import Published567Combined

/-! In a vertex disk, only the new radius of the incident half-edge
remains. The vertex germs preserve these segments through the subsequent
crossing replacements, for either orientation of the edge. -/
namespace Harborth.Arc.Disks
open Harborth.Upper

lemma Ports.vertex_iff {I : Type} {f : I → unitInterval → Point} {t : I → unitInterval} {r : ℝ}
    (p : Ports f t r) {i j : I} (ne : f j 0 ≠ f i 0) {x : Point} (near : dist x (f i 0) < r) :
    x ∈ revised f t i ∪ revised f t j ↔ x ∈ ray f t i := by
  refine ⟨?_,fun h => Or.inl (Or.inl h)⟩
  rintro ((h|⟨u,hu,rfl⟩)|(h|⟨u,_,rfl⟩))
  · exact h
  · rcases (show t i ≤ u from hu).eq_or_lt with eq|lt
    · rw [← eq,p.circle] at near; exact (lt_irrefl _ near).elim
    exact ((p.outside i u lt).not_ge near.le).elim
  · have d := dist_triangle (f j 0) x (f i 0)
    rw [dist_comm (f j 0) x] at d
    linarith [p.separate j i ne 0,p.inside h]
  linarith [p.separate j i ne u,p.positive]
end Harborth.Arc.Disks

namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Filter Topology Dart
variable {l m n : ℕ} {D F : Ordinary l m n} {t : H l m n → unitInterval} {r : ℝ}

theorem vertex_rays (p : Ports D.half t r)
    (germ : ∀ v, ∀ᶠ x in 𝓝 (D.pos v), ∀ e, x ∈ Set.range (F.arc e) ↔ x ∈ D.updated t e)
    (e : Edge l m n) :
    (∀ᶠ x in 𝓝 (D.pos (ends e).1), x ∈ Set.range (F.arc e) ↔ x ∈ ray D.half t (forward e)) ∧
    (∀ᶠ x in 𝓝 (D.pos (ends e).2), x ∈ Set.range (F.arc e) ↔ x ∈ ray D.half t (flip (forward e))) := by
  have diff : D.half (forward e) 0 ≠ D.half (flip (forward e)) 0 := by
    rw [D.beginHalf,D.beginHalf]
    exact D.inj.ne (Dart.ne (forward e))
  constructor
  · filter_upwards [germ (ends e).1,Metric.ball_mem_nhds (D.pos (ends e).1) p.positive] with x hx near
    rw [hx e,updated]
    exact p.vertex_iff diff.symm (by rw [D.beginHalf];exact near)
  filter_upwards [germ (ends e).2,Metric.ball_mem_nhds (D.pos (ends e).2) p.positive] with x hx near
  rw [hx e,updated,Set.union_comm]
  exact p.vertex_iff diff (by rw [D.beginHalf];exact near)

theorem vertex_lines (p : Ports D.half t r) (pos : F.pos = D.pos)
    (germ : ∀ v, ∀ᶠ x in 𝓝 (D.pos v), ∀ e, x ∈ Set.range (F.arc e) ↔ x ∈ D.updated t e)
    (e : Edge l m n) (s : unitInterval) (endpt : s = 0 ∨ s = 1) :
    ∃ V : Set Point, IsOpen V ∧ F.arc e s ∈ V ∧
      ∃ a b : Point, ∀ x ∈ V, x ∈ Set.range (F.arc e) → x ∈ _root_.segment ℝ a b := by
  obtain ⟨lft,rgt⟩ := vertex_rays p germ e
  rcases endpt with rfl|rfl
  · obtain ⟨U,h,o,m⟩ := mem_nhds_iff.mp lft
    rw [F.start,pos]
    exact ⟨U,o,m,_,_,fun _ hx => (h hx).mp⟩
  obtain ⟨U,h,o,m⟩ := mem_nhds_iff.mp rgt
  rw [F.finish,pos]
  exact ⟨U,o,m,_,_,fun _ hx => (h hx).mp⟩

#print axioms vertex_rays
#print axioms vertex_lines
end Harborth.TripArc.Ordinary
