import Published567CheaperPair
import Published567Minimum
import Published567Glue

/-! §2. Replace two edges in a polygonal drawing. The general comparison
works for independent and incident pairs. In the incident case the two
replacements may both start at the common vertex. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
open scoped Classical
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {z : Point}

theorem cheaper_two (poly : D.Polygonal) (ne : e ≠ d) (hit : z ∈ D.meetings e d)
    (U : Set Point) (center : z ∈ U)
    (alone : ∀ i, i ≠ e → i ≠ d → Disjoint (Set.range (D.arc i)) U)
    {A B : Set Point}
    (pa : Polygon (D.pos (ends e).1) (D.pos (ends e).2) A)
    (pb : Polygon (D.pos (ends d).1) (D.pos (ends d).2) B)
    (av : ∀ v, D.pos v ∈ A → D.pos v ∈ Set.range (D.arc e))
    (bv : ∀ v, D.pos v ∈ B → D.pos v ∈ Set.range (D.arc d))
    (apart : Disjoint (A ∩ B) U)
    (use : (A ∪ B) \ U ⊆ Set.range (D.arc e) ∪ Set.range (D.arc d))
    (both : A ∩ B ⊆ Set.range (D.arc e) ∩ Set.range (D.arc d)) : D.Cheaper := by
  let S (i : Edge l m n) := if i = e then A else if i = d then B else Set.range (D.arc i)
  have he : S e = A := by simp [S]
  have hd : S d = B := by simp [S,ne.symm]
  have same (i) (a : i ≠ e) (b : i ≠ d) : S i = Set.range (D.arc i) := by simp [S,a,b]
  have pc : ∀ i, Polygon (D.pos (ends i).1) (D.pos (ends i).2) (S i) := by
    intro i
    by_cases a : i = e
    · subst i; rwa [he]
    by_cases b : i = d
    · subst i; rwa [hd]
    rw [same i a b]
    exact poly i
  have avoid : ∀ i v, D.pos v ∈ S i → D.pos v ∈ Set.range (D.arc i) := by
    intro i
    by_cases a : i = e
    · subst i; rwa [he]
    by_cases b : i = d
    · subst i; rwa [hd]
    rw [same i a b]
    exact fun _ h => h
  obtain ⟨E,h,_,lt⟩ := cheaper_pair ne hit U center alone S pc avoid
    (fun i a b => (same i a b).subset) (by rwa [he,hd]) (by rwa [he,hd]) (by rwa [he,hd])
  exact ⟨E,h,lt⟩

variable {x y w : V l m n} {A B U : Set Point}

private lemma orient_poly (oe : ends e = (x,y) ∨ ends e = (y,x))
    (pa : Polygon (D.pos x) (D.pos y) A) :
    Polygon (D.pos (ends e).1) (D.pos (ends e).2) A := by
  rcases oe with h|h <;> rw [h]
  · exact pa
  · exact pa.reverse

private lemma keep_vertex (noVert : Disjoint (Set.range D.pos) U)
    (oe : ends e = (x,y) ∨ ends e = (y,x))
    (od : ends d = (x,w) ∨ ends d = (w,x))
    (a : A \ U ⊆ Set.range (D.arc e) ∪ (Set.range (D.arc d) \ {D.pos w}))
    (v : V l m n) (hv : D.pos v ∈ A) : D.pos v ∈ Set.range (D.arc e) := by
  rcases a ⟨hv,Set.disjoint_left.mp noVert ⟨v,rfl⟩⟩ with h|⟨h,hw⟩
  · exact h
  have vw : v ≠ w := fun eq => hw (congrArg D.pos eq)
  have vx : v = x := by
    by_contra bad
    apply D.noVertex d v _ _ h <;> rcases od with o|o <;> rw [o] <;> assumption
  subst v
  rcases oe with o|o
  · exact ⟨0,by rw [D.start,o]⟩
  · exact ⟨1,by rw [D.finish,o]⟩

theorem cheaper_oriented (poly : D.Polygonal) (ne : e ≠ d) (hit : z ∈ D.meetings e d)
    (U : Set Point) (center : z ∈ U)
    (alone : ∀ i, i ≠ e → i ≠ d → Disjoint (Set.range (D.arc i)) U)
    (noVert : Disjoint (Set.range D.pos) U)
    {x y w : V l m n}
    (oe : ends e = (x,y) ∨ ends e = (y,x))
    (od : ends d = (x,w) ∨ ends d = (w,x))
    (pa : Polygon (D.pos x) (D.pos y) A) (pb : Polygon (D.pos x) (D.pos w) B)
    (apart : Disjoint (A ∩ B) U)
    (a : A \ U ⊆ Set.range (D.arc e) ∪ (Set.range (D.arc d) \ {D.pos w}))
    (b : B \ U ⊆ Set.range (D.arc d) ∪ (Set.range (D.arc e) \ {D.pos y}))
    (both : A ∩ B ⊆ Set.range (D.arc e) ∩ Set.range (D.arc d)) : D.Cheaper := by
  refine cheaper_two poly ne hit U center alone (orient_poly oe pa) (orient_poly od pb)
    (keep_vertex noVert oe od a) (keep_vertex noVert od oe b) apart ?_ both
  rintro p ⟨ha|hb,off⟩
  · exact (a ⟨ha,off⟩).imp_right fun h => h.1
  · exact (b ⟨hb,off⟩).symm.imp_left fun h => h.1

#print axioms cheaper_two
#print axioms cheaper_oriented
end Harborth.TripArc.Ordinary
