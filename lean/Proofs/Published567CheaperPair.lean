import Published567Cheaper
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
open scoped Classical
variable {l m n : ℕ} {D : Ordinary l m n}

private lemma route {A B C E : Prop} (u : A ∨ B → C ∨ E) (v : A ∧ B → C ∧ E) :
    ((A → C) ∧ (B → E)) ∨ ((A → E) ∧ (B → C)) := by tauto

/-- Outside the surgery region, the two new paths use only old points,
and their common points must have belonged to both old paths. Inside,
the replacement paths are disjoint and no third edge enters. -/
theorem cheaper_pair {e d : Edge l m n} {z : Point} (ne : e ≠ d) (hit : z ∈ D.meetings e d)
    (U : Set Point) (center : z ∈ U)
    (alone : ∀ i, i ≠ e → i ≠ d → Disjoint (Set.range (D.arc i)) U)
    (S : Edge l m n → Set Point)
    (poly : ∀ i, Polygon (D.pos (ends i).1) (D.pos (ends i).2) (S i))
    (avoid : ∀ i v, D.pos v ∈ S i → D.pos v ∈ Set.range (D.arc i))
    (stay : ∀ i, i ≠ e → i ≠ d → S i ⊆ Set.range (D.arc i))
    (apart : Disjoint (S e ∩ S d) U)
    (use : (S e ∪ S d) \ U ⊆ Set.range (D.arc e) ∪ Set.range (D.arc d))
    (both : S e ∩ S d ⊆ Set.range (D.arc e) ∩ Set.range (D.arc d)) :
    ∃ E : Ordinary l m n, E.Polygonal ∧ E.pos = D.pos ∧ E.cost < D.cost := by
  apply cheaper (D:=D) (z:=z) ⟨e,d,ne,hit⟩ S poly avoid
  intro x _ i j ij xi xj
  have off : x ∉ U := by
    intro hx
    have on (k) (hk : x ∈ S k) : k = e ∨ k = d := by
      by_contra! h
      exact Set.disjoint_left.mp (alone k h.1 h.2) (stay k h.1 h.2 hk) hx
    apply Set.disjoint_left.mp apart _ hx
    rcases on i xi with rfl|rfl <;> rcases on j xj with rfl|rfl
    · exact (ij rfl).elim
    · exact ⟨xi,xj⟩
    · exact ⟨xj,xi⟩
    · exact (ij rfl).elim
  refine ⟨fun eq => off (eq.symm ▸ center),?_⟩
  rcases route (A:=x ∈ S e) (B:=x ∈ S d) (C:=x ∈ Set.range (D.arc e))
      (E:=x ∈ Set.range (D.arc d)) (fun h => use ⟨h,off⟩) (fun h => both h) with h|h
  · refine ⟨Equiv.refl _,fun k hk => ?_⟩
    by_cases a : k = e
    · subst k; exact h.1 hk
    by_cases b : k = d
    · subst k; exact h.2 hk
    exact stay k a b hk
  · refine ⟨Equiv.swap e d,fun k hk => ?_⟩
    by_cases a : k = e
    · subst k; rw [Equiv.swap_apply_left]; exact h.1 hk
    by_cases b : k = d
    · subst k; rw [Equiv.swap_apply_right]; exact h.2 hk
    rw [Equiv.swap_apply_of_ne_of_ne a b]
    exact stay k a b hk

#print axioms cheaper_pair
end Harborth.TripArc.Ordinary
