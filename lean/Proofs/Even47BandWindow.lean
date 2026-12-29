import Even47BandMiddle

/-! A single interior meeting of two straight segments must be transverse.
Apply the result to the marked windows of a reduced drawing. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.Arc.Disks Harborth.TripArc Harborth.TripArc.Ordinary Filter Topology
noncomputable section
variable {p q x y z : Point}

private lemma on_line (e : p ≠ q) (h : det p q x = 0) :
    ∃ t, Upper.line p q t = x := by
  unfold det at h
  by_cases f : q.1 = p.1
  · have g : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr fun z => e (Prod.ext f z).symm
    refine ⟨(x.2-p.2)/(q.2-p.2),?_⟩
    ext <;> simp only [Upper.line] <;> field_simp
    · linear_combination h
    ring
  have g := sub_ne_zero.mpr f
  refine ⟨(x.1-p.1)/(q.1-p.1),?_⟩
  ext <;> simp only [Upper.line] <;> field_simp
  · ring
  linear_combination -h

def Inner (x y z : Point) := z ∈ Seg x y ∧ z ≠ x ∧ z ≠ y

theorem Inner.param (h : Inner x y z) :
    ∃ t, 0 < t ∧ t < 1 ∧ Upper.line x y t = z := by
  obtain ⟨t,a,b,e⟩ := segment_line.mp h.1
  refine ⟨t,a.lt_of_ne ?_,b.lt_of_ne ?_,e⟩
  · rintro rfl
    exact h.2.1 (by simpa [Upper.line] using e.symm)
  rintro rfl
  exact h.2.2 (by simpa [Upper.line] using e.symm)

theorem Inner.distinct (h : Inner x y z) : x ≠ y := by
  rintro rfl
  have m := h.1
  simp [Seg] at m
  exact h.2.1 m

lemma outer_det (a : Inner p q z) (b : Inner x y z)
    (only : ∀ w ∈ Seg p q, w ∈ Seg x y → w = z) : det p q x ≠ 0 := by
  intro bad
  obtain ⟨t,e⟩ := on_line a.distinct bad
  obtain ⟨c,hc,cl,k⟩ := a.param
  have near : ∀ᶠ s in 𝓝[>] (0:ℝ), (1-s)*c+s*t ∈ Set.Ioo (0:ℝ) 1 := by
    have f : Continuous (fun s => (1-s)*c+s*t) := by fun_prop
    apply f.continuousWithinAt.eventually
    have z : (1-(0:ℝ))*c+0*t = c := by ring
    simp only [z]
    exact Ioo_mem_nhds hc cl
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,m⟩ := (pos.and (near.and small)).exists
  have eq : Upper.line z x s = z := by
    apply only
    · refine segment_line.mpr ⟨_,m.1.1.le,m.1.2.le,?_⟩
      rw [← e,← k]
      ext <;> simp only [Upper.line] <;> ring
    exact (convex_segment _ _).segment_subset b.1 (left_mem_segment ℝ _ _)
      (segment_line.mpr ⟨s,(show 0 < s from hs).le,(show s < 1 from m.2).le,rfl⟩)
  apply b.2.1
  have nz := (show 0 < s from hs).ne'
  apply Prod.ext
  · apply mul_left_cancel₀ nz
    have h := congrArg Prod.fst eq
    simp only [Upper.line] at h
    linarith
  apply mul_left_cancel₀ nz
  have h := congrArg Prod.snd eq
  simp only [Upper.line] at h
  linarith

theorem inner_cross (a : Inner p q z) (b : Inner x y z)
    (only : ∀ w ∈ Seg p q, w ∈ Seg x y → w = z) : Cross p q x y := by
  obtain ⟨s,u,v,h⟩ := a.param
  obtain ⟨t,r,l,k⟩ := b.param
  exact (meet_iff (outer_det b a (fun w i j => only w j i)) (outer_det a b only)).mp
    ⟨s,t,u,v,r,l,h.trans k.symm⟩

#print axioms inner_cross


lemma start_line {S : Set Point} (p : Polygon x y S) :
    ∃ U : Set Point, IsOpen U ∧ x ∈ U ∧ ∃ a b, ∀ z ∈ U, z ∈ S → z ∈ Seg a b := by
  induction p with
  | straight ne => exact ⟨Set.univ,isOpen_univ,Set.mem_univ _,_,_,fun _ _ h => h⟩
  | @join x y z S T p q only ih _ =>
    obtain ⟨U,op,h,a,b,k⟩ := ih
    have hx : x ∉ T := fun xt => polygon_ne p (only x p.ends.1 xt)
    exact ⟨U ∩ Tᶜ,op.inter (closed_polygon q).isOpen_compl,⟨h,hx⟩,
      a,b,fun r m i => k r m.1 (i.resolve_right m.2)⟩

variable {l m n : ℕ} {D : Ordinary l m n} {U : D.Sites}

theorem local_lines (poly : D.Polygonal) (st : D.StraightMeetings) : D.LocalLines := by
  intro e i
  have p := poly e
  by_cases z : i.val = 0
  · rw [z,D.start]; exact start_line p
  by_cases u : i.val = 1
  · rw [u,D.finish]; exact start_line p.reverse
  obtain ⟨d,ne,hit⟩ := (i.property.resolve_left z).resolve_left u
  have nv : D.arc e i.val ∉ Set.range D.pos := by
    rintro ⟨v,hv⟩
    by_cases a : v = (Upper.ends e).1
    · subst v; exact z (D.simple e (hv.symm.trans (D.start e).symm))
    by_cases b : v = (Upper.ends e).2
    · subst v; exact u (D.simple e (hv.symm.trans (D.finish e).symm))
    exact D.noVertex e v a b ⟨i.val,hv.symm⟩
  obtain ⟨a,b,_,_,_,near⟩ := st e d ne _ ⟨⟨⟨i.val,rfl⟩,hit⟩,nv⟩
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp near
  exact ⟨V,op,mem,a,b,fun _ hx => (sub hx).1.mp⟩

theorem interval_eq {f : unitInterval → Point} (cf : Continuous f) (fi : Function.Injective f)
    {a b : unitInterval} (lt : a < b) {x y : Point} (h : f '' Set.Icc a b ⊆ Seg x y) :
    Seg (f a) (f b) = f '' Set.Icc a b :=
  path_image cf fi lt (.straight (fi.ne lt.ne))
    ((subsegment cf lt.le h).trans (Set.image_subset_range _ _))

def before (M : D.Windows U) (e : Edge l m n) (i : D.Label e) :=
  D.arc e ((M e).a i)

def after (M : D.Windows U) (e : Edge l m n) (i : D.Label e) :=
  D.arc e ((M e).b i)

def Chords (M : D.Windows U) : Prop := ∀ e i,
  Seg (before M e i) (after M e i) = D.arc e '' Set.Icc ((M e).a i) ((M e).b i)

theorem choose_chords (poly : D.Polygonal) (st : D.StraightMeetings) :
    ∃ U : D.Sites, ∃ M : D.Windows U, Chords M := by
  choose V op mem small using local_lines poly st
  obtain ⟨M⟩ := windows (D:=D) (U:=V) op mem
  refine ⟨V,M,?_⟩
  intro e i
  obtain ⟨a,b,h⟩ := small e i
  exact interval_eq (D.cont e) (D.simple e) ((M e).length i) (x:=a) (y:=b)
    (fun z m => h z ((M e).localize i m) (Set.image_subset_range _ _ m))

variable {M : D.Windows U} {e d : Edge l m n}

theorem Chords.interior (c : Chords M) (i : D.Label e) (nv : D.arc e i.val ∉ Set.range D.pos) :
    Inner (before M e i) (after M e i) (D.arc e i.val) := by
  have lo : 0 < i.val := lt_of_le_of_ne (unitInterval.nonneg _) (fun h =>
    nv ⟨_,(D.start e).symm.trans (congrArg (D.arc e) h)⟩)
  have hi : i.val < 1 := lt_of_le_of_ne (unitInterval.le_one _) (fun h =>
    nv ⟨_,(D.finish e).symm.trans (congrArg (D.arc e) h.symm)⟩)
  refine ⟨?_,(D.simple e).ne ((M e).left i lo).2.ne',(D.simple e).ne ((M e).right i hi).1.ne⟩
  rw [c]
  exact ⟨i.val,(M e).contains i,rfl⟩

theorem Chords.cross (c : Chords M) (red : D.Reduced) (sep : Separate e d)
    (i : D.Label e) (j : D.Label d) (same : D.arc e i.val = D.arc d j.val) :
    Cross (before M e i) (after M e i) (before M d j) (after M d j) := by
  have h := D.separate_meeting sep ⟨i.val,rfl⟩ ⟨j.val,same.symm⟩
  have a := c.interior i h.2
  have b := c.interior j (by rw [← same]; exact h.2)
  rw [← same] at b
  apply inner_cross a b
  intro w he hd
  rw [c] at he hd
  exact red.once e d sep (D.separate_meeting sep (Set.image_subset_range _ _ he)
    (Set.image_subset_range _ _ hd)) h

#print axioms choose_chords
#print axioms Chords.cross
end
end Harborth.Even47.Band
