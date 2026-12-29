import Published567Assembly
import Published567MeetingCost

/-! Each surviving meeting may use its own permutation of edge labels. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n}

theorem cheaper {z : Point} (hit : z ∈ D.points)
    (S : Edge l m n → Set Point)
    (poly : ∀ e, Polygon (D.pos (ends e).1) (D.pos (ends e).2) (S e))
    (avoid : ∀ e v, D.pos v ∈ S e → D.pos v ∈ Set.range (D.arc e))
    (control : ∀ x ∉ Set.range D.pos, ∀ e d, e ≠ d → x ∈ S e → x ∈ S d →
      x ≠ z ∧ ∃ σ : Equiv.Perm (Edge l m n), ∀ i, x ∈ S i → x ∈ Set.range (D.arc (σ i))) :
    ∃ E : Ordinary l m n, E.Polygonal ∧ E.pos = D.pos ∧ E.cost < D.cost := by
  choose γ simple image using fun e => (poly e).path
  have old (x) (nv : x ∉ Set.range D.pos) (e d) (ne : e ≠ d)
      (he : x ∈ Set.range (γ e)) (hd : x ∈ Set.range (γ d)) :
      x ≠ z ∧ x ∈ D.points := by
    rw [image] at he hd
    obtain ⟨neq,σ,g⟩ := control x nv e d ne he hd
    exact ⟨neq,σ e,σ d,σ.injective.ne ne,⟨g e he,g d hd⟩,nv⟩
  let E : Ordinary l m n := {
    pos := D.pos
    inj := D.inj
    arc := fun e => γ e
    cont := fun e => (γ e).continuous
    simple := simple
    start := fun e => (γ e).source
    finish := fun e => (γ e).target
    noVertex := by
      intro e v a b
      rw [image]
      exact fun h => D.noVertex e v a b (avoid e v h)
    finite := by
      intro e d ne
      apply (D.finite_points.union (Set.finite_range D.pos)).subset
      intro x hx
      exact or_iff_not_imp_right.mpr fun nv => (old x nv e d ne hx.1 hx.2).2
    noTriple := by
      intro e d g ed dg eg x nv a b c
      rw [image] at a b c
      obtain ⟨_,σ,t⟩ := control x nv e d ed a b
      exact D.noTriple _ _ _ (σ.injective.ne ed) (σ.injective.ne dg) (σ.injective.ne eg)
        x nv (t e a) (t d b) (t g c) }
  refine ⟨E,?_,rfl,D.cost_lt_of_removed hit ?_ ?_⟩
  · intro e
    change Polygon (D.pos (ends e).1) (D.pos (ends e).2) (Set.range (γ e))
    rw [image]
    exact poly e
  · rintro ⟨i,j,ne,⟨a,b⟩,nv⟩
    exact (old z nv i j ne a b).1 rfl
  · rintro x ⟨i,j,ne,⟨a,b⟩,nv⟩
    exact (old x nv i j ne a b).2

#print axioms cheaper
end Harborth.TripArc.Ordinary
