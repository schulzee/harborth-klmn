import Published567Axis
import Published567Transverse

/-! §2. One chord replacement, with all other crossing germs and every
vertex germ intact. The larger isolating neighborhood contains a closed
ball on which the modification is supported. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Filter Topology
noncomputable section
variable {l m n : ℕ} {D E : Ordinary l m n} {e d : Edge l m n} {c : Point}

def Straight (D : Ordinary l m n) (e d : Edge l m n) (c : Point) : Prop :=
  ∃ p q a b : Point, Cross p q a b ∧ ∀ᶠ x in 𝓝 c,
    (x ∈ Set.range (D.arc e) ↔ x ∈ _root_.segment ℝ p q) ∧
    (x ∈ Set.range (D.arc d) ↔ x ∈ _root_.segment ℝ a b)

lemma Straight.symm (H : D.Straight e d c) : D.Straight d e c := by
  obtain ⟨p,q,a,b,cross,near⟩ := H
  exact ⟨a,b,p,q,cross.symm,near.mono fun _ h => h.symm⟩

lemma SameNear.straight (H : D.SameNear E c) (A : D.Straight e d c) : E.Straight e d c := by
  obtain ⟨p,q,a,b,cross,near⟩ := A
  refine ⟨p,q,a,b,cross,?_⟩
  filter_upwards [H,near] with x hx h
  exact ⟨(hx e).trans h.1,(hx d).trans h.2⟩

lemma Isolated.meeting {U : Set Point} (C : Isolated D e d c U)
    {x : Point} (hx : x ∈ U) {i j : Edge l m n} (ne : i ≠ j) (hit : x ∈ D.meetings i j) :
    x = c ∧ ((i = e ∧ j = d) ∨ (i = d ∧ j = e)) := by
  have which (g) (h : x ∈ Set.range (D.arc g)) : g = e ∨ g = d := by
    by_contra! off
    exact Set.disjoint_left.mp (C.alone g off.1 off.2) h hx
  rcases which i hit.1.1 with rfl|rfl <;> rcases which j hit.1.2 with rfl|rfl
  · exact (ne rfl).elim
  · exact ⟨(C.only _ hx).mp hit.1,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(C.only _ hx).mp hit.1.symm,.inr ⟨rfl,rfl⟩⟩
  · exact (ne rfl).elim

theorem step (ne : e ≠ d) (hc : c ∈ D.meetings e d) (A : Axis (D.arc e) (D.arc d) c) :
    ∃ (w : Point) (E : Ordinary l m n), E.pos = D.pos ∧ E.cost = D.cost ∧
    (∀ v, D.SameNear E (D.pos v)) ∧
    (∀ i j, i ≠ j → E.meetings i j = (Equiv.swap c w) '' D.meetings i j) ∧
    (∀ i j, i ≠ j → w ∈ E.meetings i j → E.Straight i j w) ∧
    ∀ i j, i ≠ j → ∀ x ∈ D.meetings i j, x ≠ c → x ≠ w ∧ D.SameNear E x := by
  obtain ⟨T⟩ := A.chart (D.cont _) (D.cont _) (D.simple _) (D.simple _)
    (interior_time hc.1.1 hc.2) (interior_time hc.1.2 hc.2)
  obtain ⟨V,_,C⟩ := isolate_meeting ne hc isOpen_univ (Set.mem_univ c)
  obtain ⟨δ,pδ,sub⟩ := Metric.isOpen_iff.mp C.op c C.center
  obtain ⟨U,inner,_,ρ,pρ,hρ⟩ := transverse ne hc T Metric.isOpen_ball
    (Metric.mem_ball_self (half_pos pδ))
  obtain ⟨_,F,G,alt,w,E,hw,iso,pos,cost,out,_,one,two,perm⟩ :=
    hρ (ρ/2) (half_pos pρ) (half_lt_self pρ)
  have stable (x) (off : x ∉ V) : x ≠ w ∧ D.SameNear E x := by
    have outside : x ∉ Metric.closedBall c (δ/2) :=
      fun h => off (sub (Metric.closedBall_subset_ball (half_lt_self pδ) h))
    refine ⟨fun eq => outside (eq.symm ▸ Metric.ball_subset_closedBall (inner iso.center)),?_⟩
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds outside] with y hy i
    exact out i y fun h => hy (Metric.ball_subset_closedBall (inner h))
  have localStraight : E.Straight e d w := by
    refine ⟨_,_,_,_,alt,?_⟩
    have op : IsOpen (disk c (ρ/2)) := isOpen_lt (by unfold square; fun_prop) continuous_const
    filter_upwards [op.mem_nhds hw] with x hx
    rw [one,two]
    exact ⟨F.window.within hx,G.window.within hx⟩
  refine ⟨w,E,pos,cost,fun v => (stable _ (C.clear v)).2,perm,?_,?_⟩
  · intro i j ij hit
    rcases (iso.meeting iso.center ij hit).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact localStraight
    · exact localStraight.symm
  · intro i j ij x hit nx
    exact stable x fun h => nx (C.meeting h ij hit).1

#print axioms step
end
end Harborth.TripArc.Ordinary
