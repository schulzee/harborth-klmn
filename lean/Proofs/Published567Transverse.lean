import Published567Chart
import Published567ChordCross

/-! §2. Derive port alternation and the full local replacement
from a transverse chart, including re-entry. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {c : Point}

theorem transverse (ne : e ≠ d) (hc : c ∈ D.meetings e d)
    (T : Chart (D.arc e) (D.arc d) c)
    {V : Set Point} (op : IsOpen V) (inside : c ∈ V) :
    ∃ U ⊆ V, Isolated D e d c U ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
    {x | square c x ≤ r^2} ⊆ U ∧
    ∃ (A : Contacts (D.arc e) c r U) (B : Contacts (D.arc d) c r U),
    Cross (D.arc e A.a) (D.arc e A.b) (D.arc d B.a) (D.arc d B.b) ∧
    ∃ (w : Point) (E : Ordinary l m n), w ∈ disk c r ∧ Isolated E e d w U ∧
    E.pos = D.pos ∧ E.cost = D.cost ∧
    (∀ i, ∀ x ∉ U, x ∈ Set.range (E.arc i) ↔ x ∈ Set.range (D.arc i)) ∧
    (∀ i, i ≠ e → i ≠ d → Set.range (E.arc i) = Set.range (D.arc i)) ∧
    Set.range (E.arc e) = A.window.replace ∧ Set.range (E.arc d) = B.window.replace ∧
    ∀ i j, i ≠ j → E.meetings i j = (Equiv.swap c w) '' D.meetings i j := by
  obtain ⟨U,sub,C,ρ,pos,small⟩ := reentry ne hc (op.inter (T.core_open (D.cont _) (D.cont _)))
    ⟨inside,T.center (D.simple _) (D.simple _)⟩
  refine ⟨U,fun _ h => (sub h).1,C,ρ,pos,?_⟩
  intro r pr hr
  obtain ⟨closed,A,B,finish⟩ := small r pr hr
  have hit := T.chords_meet (D.cont _) (D.cont _) (D.simple _) (D.simple _)
    (fun _ h => (sub h).2) pr (fun x h => closed (show square c x ≤ r^2 from le_of_lt h)) A B
  have diff (t u) (ht : t ∈ Set.Icc A.a A.b) (eq : square c (D.arc e t) = r^2) :
      D.arc e t ≠ D.arc d u := by
    intro h
    have center := (C.only _ (A.localize _ ht)).mp ⟨⟨t,rfl⟩,⟨u,h.symm⟩⟩
    rw [center] at eq
    exact (show square c c < r^2 by simpa [square] using pow_pos pr 2).ne eq
  have alt := cross_of_chords A.entry A.exit B.entry B.exit
    ((D.simple _).ne A.lt.ne) ((D.simple _).ne B.lt.ne)
    (diff _ _ ⟨le_rfl,A.lt.le⟩ A.entry) (diff _ _ ⟨le_rfl,A.lt.le⟩ A.entry)
    (diff _ _ ⟨A.lt.le,le_rfl⟩ A.exit) (diff _ _ ⟨A.lt.le,le_rfl⟩ A.exit) hit
  exact ⟨closed,A,B,alt,finish alt⟩

#print axioms transverse
end Harborth.TripArc.Ordinary
