import Published567LocalLines

namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
noncomputable section
variable {l m n : ℕ} {D : Ordinary l m n}

def pieces (D : Ordinary l m n) (F : D.Band → Set Point) (e : Edge l m n) :=
  ⋃ p : Gaps (D.time e), F ⟨e,p⟩

def Polygonal (E : Ordinary l m n) : Prop :=
  ∀ e, Polygon (E.pos (ends e).1) (E.pos (ends e).2) (Set.range (E.arc e))

theorem assemble_pieces (F : D.Band → Set Point)
    (inside : ∀ p, F p ⊆ D.span p ∪ (D.markSet ∪ Set.range D.pos)ᶜ)
    (sep : ∀ p q, p ≠ q → F p ∩ F q ⊆ D.span p ∩ D.span q)
    (poly : ∀ e, Polygon (D.pos (ends e).1) (D.pos (ends e).2) (D.pieces F e))
    (keep : ∀ e (i : D.Label e), D.arc e i.val ∈ D.pieces F e) :
    ∃ E : Ordinary l m n, E.Polygonal ∧ E.pos = D.pos ∧ E.cost = D.cost ∧
      ∀ e d, e ≠ d → E.meetings e d = D.meetings e d := by
  have marks (e d) (ne : e ≠ d) (z) (he : z ∈ Set.range (D.arc e))
      (hd : z ∈ Set.range (D.arc d)) : z ∈ D.pieces F e := by
    obtain ⟨t,rfl⟩ := he
    exact keep e ⟨t,.inr (.inr ⟨d,ne,hd⟩)⟩
  have avoid (e v) (h : D.pos v ∈ D.pieces F e) : D.pos v ∈ Set.range (D.arc e) := by
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
    exact Set.image_subset_range _ _
      ((inside ⟨e,p⟩ hp).resolve_right (fun off => off (.inr ⟨v,rfl⟩)))
  have eq (e d) (ne : e ≠ d) (z : Point) :
      (z ∈ D.pieces F e ∧ z ∈ D.pieces F d) ↔
      z ∈ Set.range (D.arc e) ∧ z ∈ Set.range (D.arc d) := by
    constructor
    · rintro ⟨he,hd⟩
      obtain ⟨p,hp⟩ := Set.mem_iUnion.mp he
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hd
      have hit := sep ⟨e,p⟩ ⟨d,q⟩ (fun h => ne (congrArg Sigma.fst h)) ⟨hp,hq⟩
      exact ⟨Set.image_subset_range _ _ hit.1,Set.image_subset_range _ _ hit.2⟩
    · exact fun h => ⟨marks e d ne z h.1 h.2,marks d e ne.symm z h.2 h.1⟩
  obtain ⟨E,pos,img,h,cost⟩ := D.assemble (D.pieces F) (Equiv.refl _)
    (fun e => (poly e).path) (fun _ => rfl) avoid eq
  refine ⟨E,?_,pos,cost,?_⟩
  · intro e
    rw [pos,img]
    exact poly e
  · intro e d ne
    simpa using h e d ne

#print axioms assemble_pieces
end
end Harborth.TripArc.Ordinary
