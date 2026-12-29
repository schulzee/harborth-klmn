import Published567Incident
import Published567DoubleDefs
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {c w : Point} {r s : ℝ}

structure ClearRegion (D : Ordinary l m n) (e d : Edge l m n) (U : Set Point) : Prop where
  alone : ∀ i, i ≠ e → i ≠ d → Disjoint (Set.range (D.arc i)) U
  clear : Disjoint (Set.range D.pos) U

theorem ClearRegion.union {U V} (a : D.ClearRegion e d U) (b : D.ClearRegion e d V) :
    D.ClearRegion e d (U ∪ V) :=
  ⟨fun i x y => Set.disjoint_union_right.mpr ⟨a.alone i x y,b.alone i x y⟩,
    Set.disjoint_union_right.mpr ⟨a.clear,b.clear⟩⟩

structure ClearDisk (D : Ordinary l m n) (e d : Edge l m n) (c : Point) (r : ℝ) : Prop where
  pos : 0 < r
  center : c ∈ disk c r
  region : D.ClearRegion e d (disk c r)
  distinct : ∀ {x y : Point}, x ∈ Set.range (D.arc e) → y ∈ Set.range (D.arc d) →
    square c x = r^2 → square c y = r^2 → x ≠ y

theorem clear_disk (ne : e ≠ d) (hit : c ∈ D.meetings e d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → D.ClearDisk e d c r := by
  obtain ⟨U,_,iso⟩ := isolate_meeting ne hit isOpen_univ (Set.mem_univ _)
  obtain ⟨δ,pδ,h⟩ := iso.last_contacts
  refine ⟨δ,pδ,?_⟩
  intro r pr hr
  have incl := (h r pr hr).1
  have small : disk c r ⊆ U := fun u hx => incl (show square c u ≤ r^2 from
    (show square c u < r^2 from hx).le)
  have cc : square c c < r^2 := by simpa [square] using pow_pos pr 2
  refine ⟨pr,cc,⟨fun i a b => (iso.alone i a b).mono_right small,?_⟩,?_⟩
  · exact Set.disjoint_left.mpr fun _ ⟨i,hi⟩ hv => iso.clear i (hi.symm ▸ small hv)
  · intro x y hx hy eq _ e
    subst y
    have xc := (iso.only x (incl eq.le)).mp ⟨hx,hy⟩
    exact cc.ne (xc ▸ eq)

theorem port_members {x y : Point} {S : Set Point} (a : DoubleArms x y c w S r s) :
    a.p ∈ S ∧ a.q ∈ S ∧ a.u ∈ S ∧ a.v ∈ S := by
  refine ⟨a.cover.symm.subset ?_,a.cover.symm.subset ?_,a.cover.symm.subset ?_,a.cover.symm.subset ?_⟩
  · exact .inl (.inl (.inl a.left.ends.2))
  · exact .inl (.inr (.inl a.mid.ends.1))
  · exact .inl (.inr (.inl a.mid.ends.2))
  · exact .inr (.inr (.inl a.right.ends.1))

#print axioms clear_disk
#print axioms port_members
end Harborth.TripArc.Ordinary
