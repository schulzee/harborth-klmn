import Published567CheaperTwo

/-! §2. The exchanged middle portions omit both endpoints of the
other edge. This suffices for vertex avoidance in either orientation. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {z : Point}
variable {A B U : Set Point} {x y u v : V l m n}

private lemma orient_repeat (oe : ends e = (x,y) ∨ ends e = (y,x))
    (pa : Polygon (D.pos x) (D.pos y) A) :
    Polygon (D.pos (ends e).1) (D.pos (ends e).2) A := by
  rcases oe with h|h <;> rw [h]
  · exact pa
  · exact pa.reverse

private lemma repeat_vertex (nv : Disjoint (Set.range D.pos) U)
    (od : ends d = (u,v) ∨ ends d = (v,u))
    (ha : A \ U ⊆ Set.range (D.arc e) ∪ (Set.range (D.arc d) \ {D.pos u,D.pos v}))
    (w : V l m n) (hw : D.pos w ∈ A) : D.pos w ∈ Set.range (D.arc e) := by
  rcases ha ⟨hw,Set.disjoint_left.mp nv ⟨w,rfl⟩⟩ with h|⟨h,off⟩
  · exact h
  have wu : w ≠ u := fun eq => off (Or.inl (congrArg D.pos eq))
  have wv : w ≠ v := fun eq => off (Or.inr (congrArg D.pos eq))
  exfalso
  apply D.noVertex d w _ _ h <;> rcases od with o|o <;> rw [o] <;> assumption

theorem cheaper_oriented_repeat (poly : D.Polygonal) (ne : e ≠ d) (hit : z ∈ D.meetings e d)
    (U : Set Point) (center : z ∈ U)
    (alone : ∀ i, i ≠ e → i ≠ d → Disjoint (Set.range (D.arc i)) U)
    (nv : Disjoint (Set.range D.pos) U)
    (oe : ends e = (x,y) ∨ ends e = (y,x))
    (od : ends d = (u,v) ∨ ends d = (v,u))
    (pa : Polygon (D.pos x) (D.pos y) A) (pb : Polygon (D.pos u) (D.pos v) B)
    (apart : Disjoint (A ∩ B) U)
    (ha : A \ U ⊆ Set.range (D.arc e) ∪ (Set.range (D.arc d) \ {D.pos u,D.pos v}))
    (hb : B \ U ⊆ Set.range (D.arc d) ∪ (Set.range (D.arc e) \ {D.pos x,D.pos y}))
    (both : A ∩ B ⊆ Set.range (D.arc e) ∩ Set.range (D.arc d)) : D.Cheaper := by
  refine cheaper_two poly ne hit U center alone (orient_repeat oe pa) (orient_repeat od pb)
    (repeat_vertex nv od ha) (repeat_vertex nv oe hb) apart ?_ both
  rintro p ⟨a|b,off⟩
  · exact (ha ⟨a,off⟩).imp_right fun h => h.1
  · exact (hb ⟨b,off⟩).symm.imp_left fun h => h.1

#print axioms cheaper_oriented_repeat
end Harborth.TripArc.Ordinary
