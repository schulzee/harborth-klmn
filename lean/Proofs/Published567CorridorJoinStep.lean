import Published567CorridorJoinDelete
import Published567Step

/-! Every isolated meeting permits a replacement by two chords. If
they intersect, the four distinct ports force a proper crossing.
Otherwise delete the meeting. No local chart is necessary. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Filter Topology
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {c : Point}

theorem chord_step (ne : e ≠ d) (hc : c ∈ D.meetings e d) :
    ∃ E : Ordinary l m n, E.pos = D.pos ∧ E.cost ≤ D.cost ∧
      (∀ v, D.SameNear E (D.pos v)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ E.meetings i j,
        E.Straight i j x ∨ (x ≠ c ∧ x ∈ D.meetings i j ∧ D.SameNear E x) := by
  obtain ⟨V,_,C⟩ := isolate_meeting ne hc isOpen_univ (Set.mem_univ c)
  obtain ⟨δ,pδ,sub⟩ := Metric.isOpen_iff.mp C.op c C.center
  obtain ⟨U,inner,I,ρ,pρ,hρ⟩ := reentry ne hc Metric.isOpen_ball
    (Metric.mem_ball_self (half_pos pδ))
  obtain ⟨closed,A,B,finish⟩ := hρ (ρ/2) (half_pos pρ) (half_lt_self pρ)
  have conclude (E : Ordinary l m n) (pos : E.pos = D.pos)
      (out : ∀ i, ∀ x ∉ U, x ∈ Set.range (E.arc i) ↔ x ∈ Set.range (D.arc i))
      (straight : ∀ i j, i ≠ j → ∀ x ∈ E.meetings i j, x ∈ U → E.Straight i j x) :
      (∀ v, D.SameNear E (D.pos v)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ E.meetings i j,
        E.Straight i j x ∨ (x ≠ c ∧ x ∈ D.meetings i j ∧ D.SameNear E x) := by
    have stable (x) (off : x ∉ V) : D.SameNear E x := by
      have outside : x ∉ Metric.closedBall c (δ/2) :=
        fun h => off (sub (Metric.closedBall_subset_ball (half_lt_self pδ) h))
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds outside] with y hy i
      exact out i y fun h => hy (Metric.ball_subset_closedBall (inner h))
    refine ⟨fun v => stable _ (C.clear v),?_⟩
    intro i j ij x hit
    by_cases hx : x ∈ U
    · exact .inl (straight i j ij x hit hx)
    have nx : x ≠ c := fun he => hx (he.symm ▸ I.center)
    have old : x ∈ D.meetings i j :=
      ⟨⟨(out i x hx).mp hit.1.1,(out j x hx).mp hit.1.2⟩,by rw [← pos]; exact hit.2⟩
    exact .inr ⟨nx,old,stable x fun h => nx (C.meeting h ij old).1⟩
  by_cases apart : Disjoint A.window.chord B.window.chord
  · have center : c ∈ disk c (ρ/2) := by simpa [disk,square] using pow_pos (half_pos pρ) 2
    obtain ⟨E,pos,le,out,none⟩ := delete_window I
      (fun x h => closed (show square c x ≤ (ρ/2)^2 from le_of_lt h)) center A.window B.window apart
    exact ⟨E,pos,le,conclude E pos out fun i j ij x hit hx => (none i j ij x hit hx).elim⟩
  have diff (t u) (ht : t ∈ Set.Icc A.a A.b) (eq : square c (D.arc e t) = (ρ/2)^2) :
      D.arc e t ≠ D.arc d u := by
    intro h
    have center := (I.only _ (A.localize _ ht)).mp ⟨⟨t,rfl⟩,⟨u,h.symm⟩⟩
    rw [center] at eq
    exact (show square c c < (ρ/2)^2 by simpa [square] using pow_pos (half_pos pρ) 2).ne eq
  have alt := cross_of_chords A.entry A.exit B.entry B.exit
    ((D.simple _).ne A.lt.ne) ((D.simple _).ne B.lt.ne)
    (diff _ _ ⟨le_rfl,A.lt.le⟩ A.entry) (diff _ _ ⟨le_rfl,A.lt.le⟩ A.entry)
    (diff _ _ ⟨A.lt.le,le_rfl⟩ A.exit) (diff _ _ ⟨A.lt.le,le_rfl⟩ A.exit)
    (Set.not_disjoint_iff.mp apart)
  obtain ⟨w,E,hw,iso,pos,cost,out,_,one,two,_⟩ := finish alt
  have st : E.Straight e d w := by
    refine ⟨_,_,_,_,alt,?_⟩
    have op : IsOpen (disk c (ρ/2)) := isOpen_lt (by unfold square; fun_prop) continuous_const
    filter_upwards [op.mem_nhds hw] with x hx
    rw [one,two]
    exact ⟨A.window.within hx,B.window.within hx⟩
  refine ⟨E,pos,cost.le,conclude E pos out ?_⟩
  intro i j ij x hit hx
  obtain ⟨rfl,which⟩ := iso.meeting hx ij hit
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact st
  · exact st.symm

#print axioms chord_step
end Harborth.TripArc.Ordinary
