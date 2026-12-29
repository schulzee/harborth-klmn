import Published567Ordinary
import Published567Gaps
import Published567BridgeFamily

/-! §2. Consecutive marks bound a band. Its closed middle arc
misses every other band and all marks in the entire drawing. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
noncomputable section
variable {l m n : ℕ} (D : Ordinary l m n)

def marked (e : Edge l m n) (t : unitInterval) : Prop :=
  t = 0 ∨ t = 1 ∨ ∃ d, e ≠ d ∧ D.arc e t ∈ Set.range (D.arc d)

abbrev Label (e : Edge l m n) := {t // D.marked e t}

instance finiteLabel (e : Edge l m n) : Finite (D.Label e) := by
  let S (d : Edge l m n) := {u | e ≠ d ∧ D.arc e u ∈ Set.range (D.arc d)}
  have fin (d) : (S d).Finite := by
    by_cases ne : e = d
    · simp [S,ne]
    exact ((D.finite e d ne).preimage (D.simple e).injOn).subset fun t h =>
      ⟨⟨t,rfl⟩,h.2⟩
  have h : {t | D.marked e t}.Finite :=
    (((Set.finite_iUnion fin).insert 1).insert 0).subset (by
      rintro t (a|a|⟨d,ne,h⟩)
      · exact .inl a
      · exact .inr (.inl a)
      · exact .inr (.inr (Set.mem_iUnion.mpr ⟨d,ne,h⟩)))
  exact h.to_subtype

abbrev time (e : Edge l m n) : D.Label e → unitInterval := Subtype.val
abbrev Band := Σ e : Edge l m n, Gaps (D.time e)
abbrev Sites := ∀ e : Edge l m n, D.Label e → Set Point
abbrev Windows (U : D.Sites) := ∀ e, Marks (D.arc e) (D.time e) (U e)

def markSet := Set.range (fun i : Σ e, D.Label e => D.arc i.1 i.2.val)
def span (p : D.Band) := D.arc p.1 '' Set.Icc p.2.val.1.val p.2.val.2.val
def first (p : D.Band) := D.arc p.1 p.2.val.1.val
def last (p : D.Band) := D.arc p.1 p.2.val.2.val
variable {D} {U : D.Sites} (M : D.Windows U)

def middle (p : D.Band) := (M p.1).link p.2
def entry (p : D.Band) := D.arc p.1 ((M p.1).b p.2.val.1)
def exit (p : D.Band) := D.arc p.1 ((M p.1).a p.2.val.2)

theorem windows (op : ∀ e i, IsOpen (U e i)) (inU : ∀ e i, D.arc e i.val ∈ U e i) :
    Nonempty (D.Windows U) := by
  exact ⟨fun e => Classical.choice (marks (D.cont e) (D.simple e) (t := D.time e)
    Subtype.val_injective (op e) (inU e))⟩

lemma middle_other (p : D.Band) (e : Edge l m n) (ne : p.1 ≠ e) :
    Disjoint (middle M p) (Set.range (D.arc e)) := by
  apply Set.disjoint_left.mpr
  intro z hz hit
  obtain ⟨u,_,rfl⟩ := show ∃ u ∈ Set.Icc ((M p.1).b p.2.val.1) ((M p.1).a p.2.val.2),
    D.arc p.1 u = z from hz
  exact (M p.1).avoids (D.simple _) p.2 ⟨u,.inr (.inr ⟨e,ne,hit⟩)⟩ hz

lemma middle_free (p : D.Band) : middle M p ⊆ D.markSetᶜ := by
  rintro z hz ⟨⟨e,i⟩,rfl⟩
  by_cases eq : p.1 = e
  · subst e; exact (M p.1).avoids (D.simple _) p.2 i hz
  exact Set.disjoint_left.mp (middle_other M p e eq) hz ⟨i.val,rfl⟩

lemma middle_span (p : D.Band) : middle M p ⊆ D.span p := by
  apply Set.image_mono
  exact Set.Icc_subset_Icc ((M p.1).contains _).2 ((M p.1).contains _).1

private lemma order {e : Edge l m n} {p q : Gaps (D.time e)} (ne : p ≠ q)
    (h : p.val.1.val ≤ q.val.1.val) : p.val.2.val ≤ q.val.1.val := by
  have same (eq : D.time e p.val.1 = D.time e q.val.1) : False := by
    have s := (p.property.2 q.val.2).resolve_left (eq.trans_lt q.property.1).not_ge
    have r := (q.property.2 p.val.2).resolve_left (eq.symm.trans_lt p.property.1).not_ge
    exact ne (Subtype.ext (Prod.ext (Subtype.ext eq) (Subtype.ext (le_antisymm s r))))
  exact (p.property.2 q.val.1).resolve_left (lt_of_le_of_ne h same).not_ge

theorem middle_clear (p q : D.Band) (ne : p ≠ q) : Disjoint (middle M p) (D.span q) := by
  by_cases eq : p.1 = q.1
  · obtain ⟨e,i⟩ := p
    obtain ⟨d,j⟩ := q
    change e = d at eq
    subst d
    have ij : i ≠ j := by rintro rfl; exact ne rfl
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨u,hu,k⟩
    have eq := D.simple e k
    subst u
    rcases le_total i.val.1.val j.val.1.val with h|h
    · have right := ((M e).left _ ((unitInterval.nonneg _).trans_lt i.property.1)).2
      exact right.not_ge ((order ij h).trans (hu.1.trans hs.2))
    · have left := ((M e).right _ (i.property.1.trans_le (unitInterval.le_one _))).1
      exact left.not_ge (hs.1.trans (hu.2.trans (order ij.symm h)))
  exact (middle_other M p q.1 eq).mono_right (Set.image_subset_range _ _)

theorem middle_disjoint : Pairwise fun p q => Disjoint (middle M p) (middle M q) :=
  fun p q ne => (middle_clear M p q ne).mono_right (middle_span M q)

#print axioms windows
#print axioms middle_free
#print axioms middle_clear
#print axioms middle_disjoint
end
end Harborth.TripArc.Ordinary
