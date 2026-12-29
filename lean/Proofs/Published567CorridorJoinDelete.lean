import Published567Reentry

/-! A pair of disjoint chords deletes an isolated meeting. Since the
exterior arcs can re-enter the outer neighborhood, use the original
pairwise intersection condition throughout the annulus. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Harborth.EvenStage.RealTierGeometry
open scoped Classical
noncomputable section
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n}
    {U : Set Point} {c : Point} {r : ℝ}

theorem assemble_subset (D : Ordinary l m n) (S : Edge l m n → Set Point)
    (path : ∀ i, Collar.Arc (D.pos (ends i).1) (D.pos (ends i).2) (S i))
    (avoid : ∀ i v, D.pos v ∈ S i → D.pos v ∈ Set.range (D.arc i))
    (sub : ∀ i j, i ≠ j → S i ∩ S j ⊆ Set.range (D.arc i) ∩ Set.range (D.arc j)) :
    ∃ E : Ordinary l m n, E.pos = D.pos ∧ E.cost ≤ D.cost ∧ ∀ i, Set.range (E.arc i) = S i := by
  choose γ simple image using path
  let E : Ordinary l m n := {
    pos := D.pos
    inj := D.inj
    arc := fun i => γ i
    cont := fun i => (γ i).continuous
    simple := simple
    start := fun i => (γ i).source
    finish := fun i => (γ i).target
    noVertex := by
      intro i v a b
      rw [image]
      exact fun h => D.noVertex i v a b (avoid i v h)
    finite := by
      intro i j ne
      rw [image,image]
      exact (D.finite i j ne).subset (sub i j ne)
    noTriple := by
      intro i j k ij jk ik x nv a b h
      rw [image] at a b h
      have pair := sub i j ij ⟨a,b⟩
      exact D.noTriple i j k ij jk ik x nv pair.1 pair.2 (sub j k jk ⟨b,h⟩).2 }
  refine ⟨E,rfl,?_,image⟩
  apply Nat.div_le_div_right
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases ne : i = j
  · simp [ne]
  rw [if_neg ne,if_neg ne]
  apply Set.ncard_le_ncard _ (D.finite i j ne).sdiff
  intro x h
  have pair : x ∈ Set.range (γ i) ∩ Set.range (γ j) := h.1
  rw [image,image] at pair
  exact ⟨sub i j ne pair,h.2⟩

theorem delete_window (C : Isolated D e d c U) (small : disk c r ⊆ U)
    (center : c ∈ disk c r) (A : Window (D.arc e) c r U) (B : Window (D.arc d) c r U)
    (disj : Disjoint A.chord B.chord) :
    ∃ E : Ordinary l m n, E.pos = D.pos ∧ E.cost ≤ D.cost ∧
      (∀ i, ∀ x ∉ U, x ∈ Set.range (E.arc i) ↔ x ∈ Set.range (D.arc i)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ E.meetings i j, x ∉ U := by
  let S (i : Edge l m n) := if i=e then A.replace
    else if i=d then B.replace else Set.range (D.arc i)
  have one : S e = A.replace := by simp [S]
  have two : S d = B.replace := by simp [S,C.distinct.symm]
  have rest (i) (a : i ≠ e) (b : i ≠ d) : S i = Set.range (D.arc i) := by simp [S,a,b]
  have out (i) (x) (hx : x ∉ U) : x ∈ S i ↔ x ∈ Set.range (D.arc i) := by
    by_cases a : i=e
    · subst i; rw [one]; exact A.outside (D.simple e) small hx
    by_cases b : i=d
    · subst i; rw [two]; exact B.outside (D.simple d) small hx
    rw [rest i a b]
  have path (i) : Collar.Arc (D.pos (ends i).1) (D.pos (ends i).2) (S i) := by
    rw [← D.start,← D.finish]
    by_cases a : i=e
    · subst i; rw [one]; exact A.path (D.cont _) (D.simple _)
    by_cases b : i=d
    · subst i; rw [two]; exact B.path (D.cont _) (D.simple _)
    rw [rest i a b]
    exact ⟨⟨⟨D.arc i,D.cont i⟩,rfl,rfl⟩,D.simple i,rfl⟩
  have no (x) (hx : x ∈ U) (he : x ∈ S e) (hd : x ∈ S d) : False := by
    rw [one] at he
    rw [two] at hd
    by_cases h : x ∈ disk c r
    · exact Set.disjoint_left.mp disj ((A.within h).mp he) ((B.within h).mp hd)
    have eq := (C.only x hx).mp ⟨A.original (D.simple _) h he,B.original (D.simple _) h hd⟩
    exact h (eq.symm ▸ center)
  have off (i j) (ij : i ≠ j) (x) (pair : x ∈ S i ∩ S j) : x ∉ U := by
    intro hx
    have which (k) (h : x ∈ S k) : k = e ∨ k = d := by
      by_contra! bad
      rw [rest k bad.1 bad.2] at h
      exact Set.disjoint_left.mp (C.alone k bad.1 bad.2) h hx
    rcases which i pair.1 with rfl|rfl <;> rcases which j pair.2 with rfl|rfl
    · exact ij rfl
    · exact no x hx pair.1 pair.2
    · exact no x hx pair.2 pair.1
    · exact ij rfl
  obtain ⟨E,pos,cost,im⟩ := D.assemble_subset S path (fun i v => (out i _ (C.clear v)).mp)
    (fun i j ij x h => ⟨(out i x (off i j ij x h)).mp h.1,(out j x (off i j ij x h)).mp h.2⟩)
  refine ⟨E,pos,cost,fun i x hx => by rw [im]; exact out i x hx,?_⟩
  intro i j ij x h
  apply off i j ij x
  rw [← im,← im]
  exact h.1

#print axioms assemble_subset
#print axioms delete_window
end
end Harborth.TripArc.Ordinary
