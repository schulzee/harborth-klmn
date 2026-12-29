import Even47FanTwist

namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Harborth.TripArc Filter Topology
open Harborth.TripArc.Ordinary Harborth.TripArc.Cut
noncomputable section
variable {l m n : ℕ} {D : Drawing l m n} {L : Fin n → Layout l m}

def Guided (E : Ordinary l m n) (L : Fin n → Layout l m) : Prop :=
  ∀ v p, ∀ᶠ x in 𝓝 (E.pos (cVertex v)),
    x ∈ Set.range (E.arc (oldStar p v)) → On (E.pos (cVertex v)) (dir (L v) p) x

lemma dir_ne (L : Layout l m) (p : Port l m) : dir L p ≠ 0 := by
  intro e
  have h := congrArg Prod.snd e
  by_cases a : L.top p <;> simp [dir,a] at h

lemma dir_local {d c : Point} (hd : d ≠ 0) :
    ∀ᶠ x in 𝓝 c, On c d x → x ∈ Seg c (c+d) := by
  filter_upwards [disk_near c (rad_pos hd)] with x h a
  obtain ⟨t,p,rfl⟩ := a
  rw [add_sub_cancel_left,rad_scale t p] at h
  rw [Seg,segment_eq_image']
  exact ⟨t,⟨p, (lt_of_mul_lt_mul_right (by simpa using h : t*rad d < 1*rad d)
    (rad_pos hd).le).le⟩,by rw [add_sub_cancel_left]⟩

theorem Twist.prepare (T : Twist D L) (poly : D.asOrdinary.Polygonal)
    (st : D.asOrdinary.StraightMeetings) :
    ∃ E : Ordinary l m n, E.LocalLines ∧ E.StraightMeetings ∧ Guided E L ∧
      ∀ i j, i ≠ j → E.meetings i j = D.asOrdinary.meetings i j := by
  obtain ⟨E,pos,im,m⟩ := T.images
  have guided : Guided E L := by
    intro v p
    rw [pos,im]
    exact T.guided v p
  have straight : E.StraightMeetings := by
    intro i j ne z h
    rw [m i j ne] at h
    have near : D.asOrdinary.SameNear E z := by
      filter_upwards [T.outside (T.far_meet ne h)] with w hw k
      rw [im]
      exact hw k
    exact near.straight (st i j ne z h)
  have endpoints (e) (a : unitInterval) (ep : a = 0 ∨ a = 1) :
      ∃ V : Set Point, IsOpen V ∧ E.arc e a ∈ V ∧
        ∃ p q, ∀ x ∈ V, x ∈ Set.range (E.arc e) → x ∈ Seg p q := by
    have eq : E.arc e a = D.arc e a := by
      rcases ep with rfl|rfl
      · rw [E.start,pos,D.start]
      rw [E.finish,pos,D.finish]
    by_cases atC : ∃ v, D.arc e a = center D v
    · obtain ⟨v,h⟩ := atC
      obtain ⟨p,rfl⟩ := at_center (D:=D) (v:=v) (e:=e) ⟨a,h⟩
      rw [eq,h,im]
      obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp
        ((T.guided v p).and (dir_local (c:=center D v) (dir_ne (L v) p)))
      exact ⟨V,op,mem,_,_,fun x hx k => (sub hx).2 ((sub hx).1 k)⟩
    have far (v) : T.R v < rad (D.arc e a - center D v) := by
      by_contra! h
      apply atC
      refine ⟨v,?_⟩
      rcases ep with rfl|rfl
      · rw [D.start] at h ⊢
        exact congrArg D.pos (T.disks.single v _ h)
      rw [D.finish] at h ⊢
      exact congrArg D.pos (T.disks.single v _ h)
    have lab : D.asOrdinary.marked e a := ep.imp_right Or.inl
    obtain ⟨V,op,mem,p,q,k⟩ := Band.local_lines poly st e ⟨a,lab⟩
    obtain ⟨W,sub,o,b⟩ := mem_nhds_iff.mp (T.outside far)
    rw [eq,im]
    exact ⟨V ∩ W,op.inter o,⟨mem,b⟩,p,q,fun x hx g => k _ hx.1 ((sub hx.2 e).mp g)⟩
  refine ⟨E,?_,straight,guided,m⟩
  intro e i
  by_cases ep : i.val = 0 ∨ i.val = 1
  · exact endpoints e i.val ep
  obtain ⟨d,ne,hit⟩ := (i.property.resolve_left (fun h => ep (.inl h))).resolve_left
    (fun h => ep (.inr h))
  have nv : E.arc e i.val ∉ Set.range E.pos := by
    rintro ⟨v,hv⟩
    by_cases a : v = (Upper.ends e).1
    · subst v; exact ep (.inl (E.simple e (hv.symm.trans (E.start e).symm)))
    by_cases b : v = (Upper.ends e).2
    · subst v; exact ep (.inr (E.simple e (hv.symm.trans (E.finish e).symm)))
    exact E.noVertex e v a b ⟨i.val,hv.symm⟩
  obtain ⟨a,b,_,_,_,near⟩ := straight e d ne _ ⟨⟨⟨i.val,rfl⟩,hit⟩,nv⟩
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp near
  exact ⟨V,op,mem,a,b,fun _ hx => (sub hx).1.mp⟩

#print axioms Twist.prepare


open Harborth.Even47.Parity
theorem Twist.poly (T : Twist D L) (poly : D.asOrdinary.Polygonal) (st : D.asOrdinary.StraightMeetings) :
    ∃ E : Ordinary l m n, E.Polygonal ∧ E.StraightMeetings ∧ Guided E L ∧
      ∀ e d, e ≠ d → E.meetings e d = D.asOrdinary.meetings e d := by
  obtain ⟨F,lines,straight,guide,m⟩ := T.prepare poly st
  obtain ⟨V,cv,E,poly,pos,_,img,meet⟩ := polygonize_near lines
  refine ⟨E,poly,?_,?_,fun e d ne => (meet e d ne).trans (m e d ne)⟩
  case refine_2 =>
    intro v p
    rw [pos]
    have free : F.pos (cVertex v) ∉ closure V := fun h => cv h (.inr ⟨_,rfl⟩)
    filter_upwards [guide v p,isClosed_closure.isOpen_compl.mem_nhds free] with x a b k
    exact a ((img _ k).resolve_right (fun h => b (subset_closure h)))
  intro e d ne z h
  have old := h
  rw [meet e d ne] at old
  have free : z ∉ closure V := by
    obtain ⟨u,hu⟩ := old.1.1
    exact fun x => cv x (.inl ⟨⟨e,⟨u,.inr (.inr ⟨d,ne,hu.symm ▸ old.1.2⟩)⟩⟩,hu⟩)
  have same (i) (hi : z ∈ Set.range (E.arc i)) :
      ∀ᶠ x in 𝓝 z, x ∈ Set.range (E.arc i) ↔ x ∈ Set.range (F.arc i) := by
    obtain ⟨u,rfl⟩ := hi
    have mid : u ∈ Set.Ioo 0 1 := by
      refine ⟨lt_of_le_of_ne (unitInterval.nonneg _) ?_,lt_of_le_of_ne (unitInterval.le_one _) ?_⟩
      · intro hu
        exact h.2 ⟨_,(E.start i).symm.trans (congrArg (E.arc i) hu)⟩
      intro hu
      exact h.2 ⟨_,(E.finish i).symm.trans (congrArg (E.arc i) hu.symm)⟩
    apply interior_germ (F.cont i) (E.cont i) (F.simple i) (E.simple i) mid
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds free] with x hx a
    exact (img i a).resolve_right (fun b => hx (subset_closure b))
  obtain ⟨p,q,a,b,cross,near⟩ := straight e d ne z old
  refine ⟨p,q,a,b,cross,?_⟩
  filter_upwards [same e h.1.1,same d h.1.2,near] with x s t r
  exact ⟨s.trans r.1,t.trans r.2⟩

theorem Twist.precondition (A : Drawing l m n) (T : Twist A L) (poly : A.asOrdinary.Polygonal) (st : A.asOrdinary.StraightMeetings) :
    ∃ B : Drawing l m n, B.asOrdinary.Polygonal ∧ B.asOrdinary.StraightMeetings ∧ Guided B.asOrdinary L ∧
      ∀ e d, score B e d = score A e d := by
  obtain ⟨E,p,s,g,meet⟩ := T.poly poly st
  have red : E.Reduced := by
    constructor
    · intro e d ne inc
      rw [meet e d ne]
      exact A.ordinary_reduced.clean e d ne inc
    intro e d sep
    have ne : e ≠ d := by rintro rfl; exact sep.1 rfl
    rw [meet e d ne]
    exact A.ordinary_reduced.once e d sep
  refine ⟨E.toDrawing red,p,s,g,?_⟩
  intro e d
  have h : hits (E.toDrawing red) e d ↔ hits A e d := by
    rw [hits_iff,hits_iff]
    change (Separate e d ∧ (E.meetings e d).Nonempty) ↔ _
    by_cases ne : e = d
    · subst d; simp [Separate]
    rw [meet e d ne]
  unfold score
  classical
  exact if_congr h rfl rfl


#print axioms Twist.precondition
