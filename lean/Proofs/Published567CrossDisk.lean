import Published567Splice

/-! §2. Straighten the crossing inside an isolated round disk with
alternating boundary ports. Preserve all edge images off the open disk,
including every boundary contact. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Harborth.EvenStage.RealTierGeometry
open scoped Classical
noncomputable section
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {c : Point} {r : ℝ}

private lemma isolate {I : Type} {a b : I} (S : I → Set Point) (x w : Point)
    (off : ∀ i, i ≠ a → i ≠ b → x ∉ S i) (both : x ∈ S a ∩ S b ↔ x = w)
    (i j : I) (ne : i ≠ j) :
    (x ∈ S i ∧ x ∈ S j) ↔ (i=a ∧ j=b ∨ i=b ∧ j=a) ∧ x=w := by
  constructor
  · rintro ⟨u,v⟩
    have h : i=a ∨ i=b := by by_contra! z; exact off i z.1 z.2 u
    have k : j=a ∨ j=b := by by_contra! z; exact off j z.1 z.2 v
    rcases h with rfl|rfl <;> rcases k with rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨Or.inl ⟨rfl,rfl⟩,both.mp ⟨u,v⟩⟩
    · exact ⟨Or.inr ⟨rfl,rfl⟩,both.mp ⟨v,u⟩⟩
    · exact (ne rfl).elim
  · rintro ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,eq⟩
    · exact both.mpr eq
    · exact And.symm (both.mpr eq)

structure CrossingWindow (D : Ordinary l m n) (e d : Edge l m n) (c : Point) (r : ℝ) (U : Set Point) where
  sub : disk c r ⊆ U
  distinct : e ≠ d
  first : Window (D.arc e) c r U
  second : Window (D.arc d) c r U
  alternate : Cross (D.arc e first.a) (D.arc e first.b) (D.arc d second.a) (D.arc d second.b)
  clear : ∀ v, D.pos v ∉ U
  alone : ∀ i, i ≠ e → i ≠ d → Disjoint (Set.range (D.arc i)) U
  old : Point
  old_mem : old ∈ disk c r
  only : ∀ x ∈ U, x ∈ Set.range (D.arc e) ∩ Set.range (D.arc d) ↔ x = old

theorem straighten_window {U : Set Point} (C : CrossingWindow D e d c r U) :
    ∃ (w : Point) (E : Ordinary l m n), w ∈ disk c r ∧ E.pos = D.pos ∧ E.cost = D.cost ∧
    (∀ i, ∀ x ∉ U, x ∈ Set.range (E.arc i) ↔ x ∈ Set.range (D.arc i)) ∧
    (∀ i, i ≠ e → i ≠ d → Set.range (E.arc i) = Set.range (D.arc i)) ∧
    Set.range (E.arc e) = C.first.replace ∧ Set.range (E.arc d) = C.second.replace ∧
    (Set.range (E.arc e) ∩ Set.range (E.arc d)) ∩ U = {w} ∧
    ∀ i j, i ≠ j → E.meetings i j = (Equiv.swap C.old w) '' D.meetings i j := by
  obtain ⟨w,eq,t,lt,hi,h⟩ := unique_chord C.alternate
  have inside : w ∈ disk c r := h ▸ interior_chord C.first.entry C.first.exit
    ((D.simple e).ne C.first.lt.ne) lt hi
  have win := C.sub inside
  have old := C.sub C.old_mem
  let S (i : Edge l m n) := if i=e then C.first.replace
    else if i=d then C.second.replace else Set.range (D.arc i)
  have one : S e = C.first.replace := by simp [S]
  have two : S d = C.second.replace := by simp [S,C.distinct.symm]
  have rest (i) (a : i ≠ e) (b : i ≠ d) : S i = Set.range (D.arc i) := by simp [S,a,b]
  have out (i) (x) (hx : x ∉ U) : x ∈ S i ↔ x ∈ Set.range (D.arc i) := by
    by_cases a : i=e
    · subst i; rw [one]; exact C.first.outside (D.simple e) C.sub hx
    by_cases b : i=d
    · subst i; rw [two]; exact C.second.outside (D.simple d) C.sub hx
    rw [rest i a b]
  have path (i) : Collar.Arc (D.pos (ends i).1) (D.pos (ends i).2) (S i) := by
    rw [← D.start,← D.finish]
    by_cases a : i=e
    · subst i; rw [one]; exact C.first.path (D.cont _) (D.simple _)
    by_cases b : i=d
    · subst i; rw [two]; exact C.second.path (D.cont _) (D.simple _)
    rw [rest i a b]
    exact ⟨⟨⟨D.arc i,D.cont i⟩,rfl,rfl⟩,D.simple i,rfl⟩
  have inner_hit (x) (hx : x ∈ disk c r) : x ∈ S e ∩ S d ↔ x = w := by
    rw [one,two,Set.mem_inter_iff,C.first.within hx,C.second.within hx]
    change x ∈ C.first.chord ∩ C.second.chord ↔ _
    rw [Window.chord,Window.chord,eq]; rfl
  have local_hit (x) (hx : x ∈ U) : x ∈ S e ∩ S d ↔ x = w := by
    by_cases h : x ∈ disk c r
    · exact inner_hit _ h
    rw [one,two]
    constructor
    · rintro ⟨u,v⟩
      have eqx := (C.only x hx).mp ⟨C.first.original (D.simple _) h u,
        C.second.original (D.simple _) h v⟩
      exact (h (eqx.symm ▸ C.old_mem)).elim
    · exact fun eqx => (h (eqx.symm ▸ inside)).elim
  let φ := Equiv.swap C.old w
  have fixed (x) (hx : x ∉ U) : φ x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (h.symm ▸ old)) (fun h => hx (h.symm ▸ win))
  have perm (i j) (ne : i ≠ j) (x : Point) :
      (φ x ∈ S i ∧ φ x ∈ S j) ↔ x ∈ Set.range (D.arc i) ∧ x ∈ Set.range (D.arc j) := by
    by_cases hx : x ∈ U
    · have hφ : φ x ∈ U := by
        by_cases a : x=C.old
        · simpa [φ,a] using win
        by_cases b : x=w
        · simpa [φ,b] using old
        rwa [show φ x = x from Equiv.swap_apply_of_ne_of_ne a b]
      have a := isolate S (φ x) w (fun k u v => by
        rw [rest k u v]
        exact fun h => Set.disjoint_left.mp (C.alone k u v) h hφ) (local_hit _ hφ) i j ne
      have b := isolate (fun k => Set.range (D.arc k)) x C.old
        (fun k u v h => Set.disjoint_left.mp (C.alone k u v) h hx) (C.only x hx) i j ne
      rw [a,b]
      exact and_congr_right fun _ => by rw [← show φ C.old = w from Equiv.swap_apply_left _ _,φ.injective.eq_iff]
    rw [fixed x hx,out i x hx,out j x hx]
  obtain ⟨E,pos,im,m,cost⟩ := D.assemble S φ path (fun v => fixed _ (C.clear v))
    (fun i v => (out i _ (C.clear v)).mp) perm
  refine ⟨w,E,inside,pos,cost,fun i x hx => by rw [im]; exact out i x hx,
    fun i a b => (im i).trans (rest i a b),(im e).trans one,(im d).trans two,?_,m⟩
  rw [im,im]
  ext x
  exact ⟨fun h => (local_hit x h.2).mp h.1,by rintro rfl; exact ⟨(local_hit _ win).mpr rfl,win⟩⟩

structure CrossingDisk (D : Ordinary l m n) (e d : Edge l m n) (c : Point) (r : ℝ) where
  distinct : e ≠ d
  first : Passage (D.arc e) c r
  second : Passage (D.arc d) c r
  alternate : Cross (D.arc e first.a) (D.arc e first.b) (D.arc d second.a) (D.arc d second.b)
  clear : ∀ v, D.pos v ∉ disk c r
  alone : ∀ i, i ≠ e → i ≠ d → Disjoint (Set.range (D.arc i)) (disk c r)
  old : Point
  old_mem : old ∈ disk c r
  only : ∀ x ∈ disk c r, x ∈ Set.range (D.arc e) ∩ Set.range (D.arc d) ↔ x = old

theorem straighten (C : CrossingDisk D e d c r) :
    ∃ (w : Point) (E : Ordinary l m n), w ∈ disk c r ∧ E.pos = D.pos ∧ E.cost = D.cost ∧
    (∀ i, ∀ x ∉ disk c r, x ∈ Set.range (E.arc i) ↔ x ∈ Set.range (D.arc i)) ∧
    (∀ i, i ≠ e → i ≠ d → Set.range (E.arc i) = Set.range (D.arc i)) ∧
    Set.range (E.arc e) = C.first.replace ∧ Set.range (E.arc d) = C.second.replace ∧
    (Set.range (E.arc e) ∩ Set.range (E.arc d)) ∩ disk c r = {w} ∧
    ∀ i j, i ≠ j → E.meetings i j = (Equiv.swap C.old w) '' D.meetings i j := by
  exact straighten_window (U := disk c r)
    ⟨Set.Subset.refl _,C.distinct,C.first.window,C.second.window,C.alternate,C.clear,C.alone,
      C.old,C.old_mem,C.only⟩

#print axioms straighten_window
#print axioms straighten
end
end Harborth.TripArc.Ordinary
