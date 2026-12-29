import Published567RepeatedGeometryPath

/-! Retain the old spokes in one disk and straighten the other. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {x y u v c d : Point} {S T U V E F : Set Point} {r s : ℝ}

def Repair (x y : Point) (U S E : Set Point) :=
  ∃ A, Polygon x y A ∧ (A \ U ⊆ S) ∧ A ∩ U ⊆ E

lemma repair_of_cover {A : Set Point} (p : Polygon x y A)
    (sub : A ⊆ V ∪ E) (inS : V ⊆ S) (out : Disjoint V U) (ends : E \ U ⊆ S) :
    Repair x y U S E := by
  refine ⟨A,p,?_,?_⟩
  · rintro z ⟨h,k⟩
    exact (sub h).elim (fun e => inS e) (fun e => ends ⟨e,k⟩)
  rintro z ⟨h,k⟩
  exact (sub h).resolve_left fun e => Set.disjoint_left.mp out e k

namespace DoubleArms
variable (a : DoubleArms x y c d S r s)

lemma frame : a.outer ∪ a.M ⊆ S :=
  Set.union_subset a.outer_sub (fun _ h => (a.mid_sub h).1)

lemma fix_first (ps : 0 < s) : Repair x y (disk c r) S (_root_.segment ℝ a.p a.q) := by
  obtain ⟨F,hF,f⟩ := spoke_pair a.third a.fourth a.uv ps
  obtain ⟨A,p,h⟩ := a.stitch a (.straight a.pq) f
  refine repair_of_cover (V:=(a.outer ∪ a.M) ∪ F) p ?_ ?_ ?_ ?_
  · intro w hw
    rcases h hw with z|z|z
    · exact .inl (.inl z)
    · exact .inr z
    exact .inl (.inr z)
  · apply Set.union_subset a.frame
    intro w hw
    rw [a.cover]
    exact (hF hw).elim (fun z => .inr (.inl z)) (fun z => .inr (.inr (.inr z)))
  · apply Set.disjoint_left.mpr
    rintro w (e|e) z
    · exact Set.disjoint_left.mp a.outside e (.inl z)
    apply Set.disjoint_left.mp a.apart (show square c w ≤ r^2 from (show square c w < r^2 from z).le)
    exact (hF e).elim (fun l => (radial_le a.third l).1) (fun l => (radial_le a.fourth l).1)
  rintro w ⟨h,off⟩
  rcases chord_parts a.first a.second a.pq h with rfl|rfl|e
  · exact a.outer_sub (.inl a.left.ends.2)
  · exact (a.mid_sub a.mid.ends.1).1
  exact (off e).elim

lemma fix_second (pr : 0 < r) : Repair x y (disk d s) S (_root_.segment ℝ a.u a.v) := by
  obtain ⟨E,hE,e⟩ := spoke_pair a.first a.second a.pq pr
  obtain ⟨A,p,h⟩ := a.stitch a e (.straight a.uv)
  refine repair_of_cover (V:=(a.outer ∪ a.M) ∪ E) p ?_ ?_ ?_ ?_
  · intro w hw
    rcases h hw with z|z|z
    · exact .inl (.inl z)
    · exact .inl (.inr z)
    exact .inr z
  · apply Set.union_subset a.frame
    intro w hw
    rw [a.cover]
    exact (hE hw).elim (fun z => .inl (.inl (.inr z))) (fun z => .inl (.inr (.inr z)))
  · apply Set.disjoint_left.mpr
    rintro w (h|h) z
    · exact Set.disjoint_left.mp a.outside h (.inr z)
    apply Set.disjoint_left.mp a.apart.symm (show square d w ≤ s^2 from (show square d w < s^2 from z).le)
    exact (hE h).elim (fun l => (radial_le a.first l).1) (fun l => (radial_le a.second l).1)
  rintro w ⟨h,off⟩
  rcases chord_parts a.third a.fourth a.uv h with rfl|rfl|z
  · exact (a.mid_sub a.mid.ends.2).1
  · exact a.outer_sub (.inr a.right.ends.1)
  exact (off z).elim
end DoubleArms

lemma single_repair (a : Repair x y U S E) (b : Repair u v U T F) (dis : Disjoint E F) :
    ∃ A B, Polygon x y A ∧ Polygon u v B ∧ Disjoint (A ∩ B) U ∧
      (A \ U ⊆ S ∪ (T \ {u,v})) ∧ (B \ U ⊆ T ∪ (S \ {x,y})) ∧ A ∩ B ⊆ S ∩ T := by
  obtain ⟨A,p,a,i⟩ := a
  obtain ⟨B,q,b,j⟩ := b
  have off : Disjoint (A ∩ B) U := Set.disjoint_left.mpr fun _ h k =>
    Set.disjoint_left.mp dis (i ⟨h.1,k⟩) (j ⟨h.2,k⟩)
  refine ⟨A,B,p,q,off,a.trans Set.subset_union_left,b.trans Set.subset_union_left,?_⟩
  intro w hw
  have h := Set.disjoint_left.mp off hw
  exact ⟨a ⟨hw.1,h⟩,b ⟨hw.2,h⟩⟩

#print axioms DoubleArms.fix_first
#print axioms DoubleArms.fix_second
end
end Harborth.Arc.Disks
