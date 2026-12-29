import Published567DoubleDefs
import Published567Reconnect
import Published567Erase

/-! Retain both end pieces of the first polygon. The middle may come from
either polygon. Both connectors can be straight chords or retained spokes. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {x y u v c d : Point} {S T : Set Point} {r s : ℝ}

lemma chord_parts {p q : Point} (a : square c p = r^2) (b : square c q = r^2)
    (ne : p ≠ q) {w : Point} (hit : w ∈ _root_.segment ℝ p q) :
    w = p ∨ w = q ∨ w ∈ disk c r := by
  obtain ⟨t,lo,hi,rfl⟩ := segment_line.mp hit
  rcases lo.eq_or_lt with h|l
  · left;rw [← h];simp [Upper.line]
  rcases hi.eq_or_lt with h|h
  · right;left;rw [h];simp [Upper.line]
  exact .inr (.inr (interior_chord a b ne l h))

lemma spoke_pair {p q : Point} (a : square c p = r^2) (b : square c q = r^2)
    (ne : p ≠ q) (pr : 0 < r) :
    ∃ L ⊆ _root_.segment ℝ c p ∪ _root_.segment ℝ c q, Polygon p q L := by
  have pc : p ≠ c := by rintro rfl;exact (pow_pos pr 2).ne (by simpa [square] using a)
  have cq : c ≠ q := by rintro rfl;exact (pow_pos pr 2).ne (by simpa [square] using b)
  rw [segment_symm ℝ c p]
  exact (Polygon.straight pc).erase_join (.straight cq) ne

namespace DoubleArms
variable (a : DoubleArms x y c d S r s) (b : DoubleArms u v c d T r s)

def outer := a.L ∪ a.R

lemma outer_sub : a.outer ⊆ S := by
  rintro w (l|l) <;> rw [a.cover]
  · exact .inl (.inl (.inl l))
  exact .inr (.inr (.inl l))

lemma mid_sub : a.M ⊆ S \ {x,y} := by
  intro w h
  refine ⟨by rw [a.cover];exact .inl (.inr (.inl h)),?_⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro (rfl|rfl)
  · exact Set.disjoint_left.mp a.lm a.left.ends.1 h
  exact Set.disjoint_left.mp a.mr h a.right.ends.2

lemma outer_disjoint : Disjoint a.outer a.M :=
  Disjoint.union_left a.lm a.mr.symm

lemma outside : Disjoint (a.outer ∪ a.M) (disk c r ∪ disk d s) := by
  apply Set.disjoint_left.mpr
  rintro w ((l|h)|m) (f|g)
  · exact (a.lp _ l (fun e => (show square c w < r^2 from f).ne (e.symm ▸ a.first))).not_ge
      (show square c w < r^2 from f).le
  · exact (a.ld _ l).not_gt g
  · exact (a.rc _ h).not_gt f
  · exact (a.rv _ h (fun e => (show square d w < s^2 from g).ne (e.symm ▸ a.fourth))).not_gt g
  · exact (a.mq _ m (fun e => (show square c w < r^2 from f).ne (e.symm ▸ a.second))).not_gt f
  exact (a.mu _ m (fun e => (show square d w < s^2 from g).ne (e.symm ▸ a.third))).not_gt g

lemma stitch {E F : Set Point} (e : Polygon a.p b.q E) (f : Polygon b.u a.v F) :
    ∃ A, Polygon x y A ∧ A ⊆ (a.outer ∪ b.M) ∪ (E ∪ F) := by
  have pv : a.p ≠ a.v := fun h => Set.disjoint_left.mp a.lr a.left.ends.2 (h.symm ▸ a.right.ends.1)
  have xy : x ≠ y := fun h => Set.disjoint_left.mp a.lr a.left.ends.1 (h.symm ▸ a.right.ends.2)
  obtain ⟨P,hP,p⟩ := e.erase_three b.mid f pv
  obtain ⟨A,hA,k⟩ := a.left.erase_three p a.right xy
  refine ⟨A,k,?_⟩
  intro w hw
  rcases hA hw with (z|z)|z
  · exact .inl (.inl (.inl z))
  · rcases hP z with (z|z)|z
    · exact .inr (.inl z)
    · exact .inl (.inr z)
    exact .inr (.inr z)
  exact .inl (.inl (.inr z))

end DoubleArms
end
end Harborth.Arc.Disks
