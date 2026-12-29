import Published567Isolation

/-! §2. Isolate any nonvertex meeting, choose the last contacts and
splice the two chords if the four contacts alternate. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {g : unitInterval → Point} {c : Point} {r : ℝ} {U : Set Point}

def Contacts.window (A : Contacts g c r U) : Window g c r U where
  a := A.a
  b := A.b
  lo := A.lo
  lt := A.lt
  hi := A.hi
  entry := A.entry
  exit := A.exit
  tails := by
    intro t ht
    change square c (g t) < r^2 at ht
    constructor
    · rcases lt_trichotomy t A.a with h|h|h
      · exact (ht.asymm (A.before t h)).elim
      · exact (ht.ne (h.symm ▸ A.entry)).elim
      · exact h
    · rcases lt_trichotomy t A.b with h|h|h
      · exact h
      · exact (ht.ne (h.symm ▸ A.exit)).elim
      · exact (ht.asymm (A.after t h)).elim
  localize := fun t lo hi => A.localize t ⟨lo.le,hi.le⟩

end
end Harborth.Arc.Disks

namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {c : Point}

theorem reentry (ne : e ≠ d) (hc : c ∈ D.meetings e d)
    {V : Set Point} (op : IsOpen V) (inside : c ∈ V) :
    ∃ U ⊆ V, Isolated D e d c U ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
    {x | square c x ≤ r^2} ⊆ U ∧
    ∃ (A : Contacts (D.arc e) c r U) (B : Contacts (D.arc d) c r U),
    Cross (D.arc e A.a) (D.arc e A.b) (D.arc d B.a) (D.arc d B.b) →
    ∃ (w : Point) (E : Ordinary l m n), w ∈ disk c r ∧ Isolated E e d w U ∧
    E.pos = D.pos ∧ E.cost = D.cost ∧
    (∀ i, ∀ x ∉ U, x ∈ Set.range (E.arc i) ↔ x ∈ Set.range (D.arc i)) ∧
    (∀ i, i ≠ e → i ≠ d → Set.range (E.arc i) = Set.range (D.arc i)) ∧
    Set.range (E.arc e) = A.window.replace ∧ Set.range (E.arc d) = B.window.replace ∧
    ∀ i j, i ≠ j → E.meetings i j = (Equiv.swap c w) '' D.meetings i j := by
  obtain ⟨U,sub,C⟩ := isolate_meeting ne hc op inside
  obtain ⟨ρ,pρ,hρ⟩ := C.last_contacts
  refine ⟨U,sub,C,ρ,pρ,?_⟩
  intro r pr hr
  obtain ⟨closed,⟨A⟩,⟨B⟩,_⟩ := hρ r pr hr
  refine ⟨closed,A,B,?_⟩
  intro alt
  have small : disk c r ⊆ U := fun x h => closed (show square c x ≤ r^2 from le_of_lt h)
  have center : c ∈ disk c r := by simpa [disk,square] using pow_pos pr 2
  let W : CrossingWindow D e d c r U :=
    ⟨small,ne,A.window,B.window,alt,C.clear,C.alone,c,center,C.only⟩
  obtain ⟨w,E,hw,pos,cost,outside,rest,first,second,unique,perm⟩ := straighten_window W
  refine ⟨w,E,hw,⟨ne,C.op,small hw,?_,?_,?_⟩,pos,cost,outside,rest,first,second,perm⟩
  · intro v; rw [pos]; exact C.clear v
  · intro i ie id; rw [rest i ie id]; exact C.alone i ie id
  · intro x hx
    rw [← Set.mem_singleton_iff,← unique]
    exact ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩

#print axioms reentry
end Harborth.TripArc.Ordinary
