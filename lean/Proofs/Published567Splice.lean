import Published567Ordinary
import Published567Chords

/-! Reassemble continuous simple arcs when a permutation of the plane
matches every pairwise meeting set. The permutation need not be continuous.
It only tracks meeting points and fixes all vertices. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Harborth.EvenStage.RealTierGeometry
open scoped Classical
noncomputable section
variable {l m n : ℕ} (D : Ordinary l m n)

theorem assemble (S : Edge l m n → Set Point) (φ : Point ≃ Point)
    (path : ∀ e, Collar.Arc (D.pos (ends e).1) (D.pos (ends e).2) (S e))
    (fix : ∀ v, φ (D.pos v) = D.pos v)
    (avoid : ∀ e v, D.pos v ∈ S e → D.pos v ∈ Set.range (D.arc e))
    (matchPoints : ∀ i j, i ≠ j → ∀ x,
      (φ x ∈ S i ∧ φ x ∈ S j) ↔ x ∈ Set.range (D.arc i) ∧ x ∈ Set.range (D.arc j)) :
    ∃ E : Ordinary l m n, E.pos = D.pos ∧ (∀ e, Set.range (E.arc e) = S e) ∧
      (∀ i j, i ≠ j → E.meetings i j = φ '' D.meetings i j) ∧ E.cost = D.cost := by
  choose γ simple image using path
  have vertex (x : Point) : φ x ∈ Set.range D.pos ↔ x ∈ Set.range D.pos := by
    constructor
    · rintro ⟨v,e⟩; exact ⟨v,φ.injective ((fix v).trans e)⟩
    · rintro ⟨v,rfl⟩; exact ⟨v,(fix v).symm⟩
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
      rw [image,image]
      refine ((D.finite e d ne).image φ).subset ?_
      intro z h
      obtain ⟨x,rfl⟩ := φ.surjective z
      exact ⟨x,(matchPoints e d ne x).mp h,rfl⟩
    noTriple := by
      intro e d g ed dg eg z nv a b c
      obtain ⟨x,rfl⟩ := φ.surjective z
      rw [image] at a b c
      have k := (matchPoints e d ed x).mp ⟨a,b⟩
      exact D.noTriple e d g ed dg eg x (mt (vertex x).mpr nv) k.1 k.2
        ((matchPoints d g dg x).mp ⟨b,c⟩).2 }
  have matchSet (i j) (ne : i ≠ j) : E.meetings i j = φ '' D.meetings i j := by
    ext z
    obtain ⟨x,rfl⟩ := φ.surjective z
    change (φ x ∈ Set.range (γ i) ∩ Set.range (γ j) ∧ φ x ∉ Set.range D.pos) ↔ _
    rw [image,image,Set.mem_inter_iff,matchPoints i j ne x,vertex]
    constructor
    · exact fun h => ⟨x,h,rfl⟩
    · rintro ⟨y,h,e⟩
      exact φ.injective e ▸ h
  refine ⟨E,rfl,image,matchSet,?_⟩
  unfold cost
  congr 1
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by
    by_cases ne : e=d
    · simp [ne]
    rw [matchSet e d ne,Set.ncard_image_of_injective _ φ.injective]

#print axioms assemble
end
end Harborth.TripArc.Ordinary
