import Published567ArmsDefs
import Published567Reconnect
import Published567Erase

/-! §2. Reconnect two arcs with a common start. After possibly exchanging
the two initial arms, erase loops in each route. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {x y z c : Point} {S T : Set Point} {r : ℝ}

namespace ArmsAt
variable (a : ArmsAt x y c S r) (b : ArmsAt x z c T r)

lemma in_left : a.L ⊆ S \ {y} := by
  intro w h
  refine ⟨by rw [a.cover];exact Or.inl (Or.inl h),?_⟩
  rintro (e : w = y)
  subst w
  exact Set.disjoint_left.mp a.apart h a.right.ends.2

lemma in_right : a.R ⊆ S := by
  intro w h;rw [a.cover];exact Or.inr (Or.inl h)

lemma outer_left {w : Point} (hw : w ∈ a.L) : w ∉ disk c r := by
  change ¬ square c w < r^2
  by_cases h : w = a.p
  · rw [h,a.first];exact lt_irrefl _
  exact (a.before w hw h).not_gt

lemma outer_right {w : Point} (hw : w ∈ a.R) : w ∉ disk c r := by
  change ¬ square c w < r^2
  by_cases h : w = a.q
  · rw [h,a.second];exact lt_irrefl _
  exact (a.after w hw h).not_gt

structure Route (a : ArmsAt x y c S r) (b : ArmsAt x z c T r) (A : Set Point) : Prop where
  poly : Polygon x z A
  sub : A ⊆ (a.L ∪ _root_.segment ℝ a.p b.q) ∪ b.R
  outer : A \ disk c r ⊆ a.L ∪ b.R
  inner : A ∩ disk c r ⊆ _root_.segment ℝ a.p b.q

lemma route (ne : a.p ≠ b.q) : ∃ A, Route a b A := by
  have xz : x ≠ z := fun h => Set.disjoint_left.mp b.apart b.left.ends.1 (h.symm ▸ b.right.ends.2)
  obtain ⟨A,sub,poly⟩ := a.left.erase_three (.straight ne) b.right xz
  refine ⟨A,poly,sub,?_,?_⟩
  · rintro w ⟨hw,off⟩
    rcases sub hw with (l|h)|d
    · exact Or.inl l
    · obtain ⟨t,lo,hi,rfl⟩ := segment_line.mp h
      rcases lo.eq_or_lt with h|l
      · rw [← h];simp only [Upper.line,sub_zero,one_mul,zero_mul,add_zero,Prod.mk.eta]
        exact Or.inl a.left.ends.2
      rcases hi.eq_or_lt with h|u
      · rw [h];simp only [Upper.line,sub_self,zero_mul,one_mul,zero_add,Prod.mk.eta]
        exact Or.inr b.right.ends.1
      exact (off (interior_chord a.first b.second ne l u)).elim
    exact Or.inr d
  rintro w ⟨hw,inside⟩
  rcases sub hw with (l|h)|d
  · exact (a.outer_left l inside).elim
  · exact h
  exact (b.outer_right d inside).elim
end ArmsAt

variable (a : ArmsAt x y c S r) (b : ArmsAt x z c T r)
    (pp : a.p ≠ b.p) (pq : a.p ≠ b.q) (qp : a.q ≠ b.p) (qq : a.q ≠ b.q)
include pp pq qp qq

theorem incident_routes :
    ∃ A B, Disjoint (A ∩ B) (disk c r) ∧
      ((ArmsAt.Route a a A ∧ ArmsAt.Route b b B) ∨
       (ArmsAt.Route b a A ∧ ArmsAt.Route a b B)) := by
  rcases reconnect_other a.first a.second b.first b.second a.distinct b.distinct pp pq qp qq with d|d
  · obtain ⟨A,ha⟩ := a.route a a.distinct
    obtain ⟨B,hb⟩ := b.route b b.distinct
    exact ⟨A,B,Set.disjoint_left.mpr (fun _ h u => Set.disjoint_left.mp d
      (ha.inner ⟨h.1,u⟩) (hb.inner ⟨h.2,u⟩)),.inl ⟨ha,hb⟩⟩
  obtain ⟨A,ha⟩ := b.route a qp.symm
  obtain ⟨B,hb⟩ := a.route b pq
  rw [segment_symm ℝ a.q b.p] at d
  exact ⟨A,B,Set.disjoint_left.mpr (fun _ h u => Set.disjoint_left.mp d
    (hb.inner ⟨h.2,u⟩) (ha.inner ⟨h.1,u⟩)),.inr ⟨ha,hb⟩⟩

theorem incident_geometry :
    ∃ A B, Polygon x y A ∧ Polygon x z B ∧
      (A \ disk c r ⊆ S ∪ (T \ {z})) ∧ (B \ disk c r ⊆ T ∪ (S \ {y})) ∧
      Disjoint (A ∩ B) (disk c r) ∧ (A ∪ B) \ disk c r ⊆ S ∪ T ∧ A ∩ B ⊆ S ∩ T := by
  obtain ⟨A,B,apart,h⟩ := incident_routes a b pp pq qp qq
  have off {w : Point} (hw : w ∈ A ∩ B) := fun u => Set.disjoint_left.mp apart hw u
  have u : A \ disk c r ⊆ S ∪ (T \ {z}) := by
    intro w hw
    rcases h with ⟨l,_⟩|⟨l,_⟩
    · exact Or.inl ((l.outer hw).elim (fun e => (a.in_left e).1) (fun e => a.in_right e))
    exact (l.outer hw).elim (fun e => Or.inr (b.in_left e)) (fun e => Or.inl (a.in_right e))
  have v : B \ disk c r ⊆ T ∪ (S \ {y}) := by
    intro w hw
    rcases h with ⟨_,l⟩|⟨_,l⟩
    · exact Or.inl ((l.outer hw).elim (fun e => (b.in_left e).1) (fun e => b.in_right e))
    exact (l.outer hw).elim (fun e => Or.inr (a.in_left e)) (fun e => Or.inl (b.in_right e))
  refine ⟨A,B,?_,?_,u,v,apart,?_,?_⟩
  · exact h.elim (fun h => h.1.poly) (fun h => h.1.poly)
  · exact h.elim (fun h => h.2.poly) (fun h => h.2.poly)
  · rintro w ⟨l|l,o⟩
    · exact (u ⟨l,o⟩).elim Or.inl (fun e => Or.inr e.1)
    exact (v ⟨l,o⟩).elim Or.inr (fun e => Or.inl e.1)
  intro w hw
  rcases h with ⟨l,m⟩|⟨l,m⟩
  · exact ⟨(l.outer ⟨hw.1,off hw⟩).elim (fun e => (a.in_left e).1) (fun e => a.in_right e),
      (m.outer ⟨hw.2,off hw⟩).elim (fun e => (b.in_left e).1) (fun e => b.in_right e)⟩
  rcases l.outer ⟨hw.1,off hw⟩ with f|f <;> rcases m.outer ⟨hw.2,off hw⟩ with g|g
  · exact ⟨(a.in_left g).1,(b.in_left f).1⟩
  · exact (Set.disjoint_left.mp b.apart f g).elim
  · exact (Set.disjoint_left.mp a.apart g f).elim
  exact ⟨a.in_right f,b.in_right g⟩

#print axioms incident_routes
#print axioms incident_geometry
end
end Harborth.Arc.Disks
