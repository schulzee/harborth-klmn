import PencilSpectralTrim

/-! Cutting a segment at an interior point whose abscissa avoids the
other piece's two endpoints. A shared endpoint contributes exactly
when the retained half contains it. -/
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Ribbon Harborth.Ribbon.Segment
open scoped Classical
noncomputable section
variable {s t : Segment} {a p : Point} {b : Bool}

private lemma clear_ne (ht : Segment.Clear t s) {x : ℝ}
    (tx : t.l ≤ x ∧ x ≤ t.r) (sx : s.l ≤ x ∧ x ≤ s.r) : t.y x ≠ s.y x := by
  intro eq
  have l : lo t s ≤ x := max_le tx.1 sx.1
  have r : x ≤ hi t s := le_min tx.2 sx.2
  have span : lo t s < hi t s := by
    refine max_lt_iff.mpr ⟨lt_min t.lt ?_,lt_min ?_ s.lt⟩
    · exact lt_of_le_of_ne (tx.1.trans sx.2) ht.1.lr
    · exact lt_of_le_of_ne (sx.1.trans tx.2) ht.1.rl.symm
  rcases l.eq_or_lt with e|l
  · exact ht.1.start span (e.symm ▸ eq)
  rcases r.eq_or_lt with e|r
  · exact ht.1.finish span (e ▸ eq)
  have slopes : t.slope ≠ s.slope := by
    intro he
    apply ht.1.start span
    unfold y at eq ⊢
    rw [he] at eq ⊢
    exact congrArg (_ + ·) (add_left_cancel eq)
  obtain ⟨tl,sl⟩ := max_lt_iff.mp l
  obtain ⟨tr,sr⟩ := lt_min_iff.mp r
  exact ht.2 ((cross_iff_proper t s).mpr ⟨x,⟨tl,tr⟩,⟨sl,sr⟩,eq,slopes⟩)

lemma clear_no_meet (hp : interior s p) (ht : Segment.Clear t s) : ¬ interior t p := by
  intro h
  exact clear_ne ht ⟨h.1.le,h.2.1.le⟩ ⟨hp.1.le,hp.2.1.le⟩ (h.2.2.trans hp.2.2.symm)

private lemma joint_loc (ht : Segment.Joint t s b) {x : ℝ}
    (tx : t.l ≤ x ∧ x ≤ t.r) (sx : s.l ≤ x ∧ x ≤ s.r) (eq : t.y x = s.y x) :
    (x = s.l ∧ endpoint t s.left) ∨ (x = s.r ∧ endpoint t s.right) := by
  cases ht with
  | right e _ ne =>
    obtain ⟨u,v⟩ := Prod.mk.inj e
    rw [u] at v
    exact .inl ⟨unique_crossing ne eq v,.inl e⟩
  | left e _ ne =>
    obtain ⟨u,v⟩ := Prod.mk.inj e
    rw [u] at v
    exact .inr ⟨unique_crossing ne eq v,.inr e⟩
  | first e =>
    have he : t.l = s.r := congrArg Prod.fst e
    exact .inr ⟨le_antisymm sx.2 (he ▸ tx.1),.inl e⟩
  | second e =>
    have he : t.r = s.l := congrArg Prod.fst e
    exact .inl ⟨le_antisymm (he ▸ tx.2) sx.1,.inr e⟩

lemma joint_no_meet (hp : interior s p) (ht : Segment.Joint t s b) : ¬ interior t p := by
  intro h
  rcases joint_loc ht ⟨h.1.le,h.2.1.le⟩ ⟨hp.1.le,hp.2.1.le⟩ (h.2.2.trans hp.2.2.symm)
    with ⟨e,_⟩|⟨e,_⟩
  · exact hp.1.ne' e
  · exact hp.2.1.ne e

variable (K : Type) [Field K] [CharP K 2]

private lemma score_zero (ll : t.l ≠ s.l) (rr : t.r ≠ s.r) (lr : t.l ≠ s.r) (rl : t.r ≠ s.l)
    (avoid : ∀ x, (t.l ≤ x ∧ x ≤ t.r) → (s.l ≤ x ∧ x ≤ s.r) → t.y x ≠ s.y x) :
    Segment.score K t s = 0 := by
  have aux (x) (l : lo t s ≤ x) (r : x ≤ hi t s) : t.y x ≠ s.y x :=
    avoid x ⟨(le_max_left _ _).trans l,r.trans (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans l,r.trans (min_le_right _ _)⟩
  rw [crossing K ⟨ll,rr,lr,rl,fun h => aux _ le_rfl h.le,fun h => aux _ h.le le_rfl⟩]
  apply if_neg
  intro cross
  obtain ⟨x,u,v,e,_⟩ := (cross_iff_proper _ _).mp cross
  exact avoid x ⟨u.1.le,u.2.le⟩ ⟨v.1.le,v.2.le⟩ e

private lemma ends_ne (s : Segment) : s.left ≠ s.right :=
  fun h => s.lt.ne (congrArg Prod.fst h)

lemma lead_clear (hp : interior s p) (ha : endpoint s a) (ht : Segment.Clear t s)
    (hl : p.1 ≠ t.l) (hr : p.1 ≠ t.r) : Segment.score K t (lead s p hp a) = 0 := by
  rcases ha with rfl|rfl
  · rw [lead,if_pos rfl]
    refine score_zero K ?_ ?_ ?_ ?_ ?_
    · exact ht.1.ll
    · exact hr.symm
    · exact hl.symm
    · exact ht.1.rl
    exact fun _ tx sx => clear_ne ht tx ⟨sx.1,sx.2.trans hp.2.1.le⟩
  · rw [lead,if_neg (ends_ne s)]
    refine score_zero K ?_ ?_ ?_ ?_ ?_
    · exact hl.symm
    · exact ht.1.rr
    · exact ht.1.lr
    · exact hr.symm
    exact fun _ tx sx => clear_ne ht tx ⟨hp.1.le.trans sx.1,sx.2⟩

private lemma off_left (hp : interior s p) (ht : Segment.Joint t s b)
    (hl : p.1 ≠ t.l) (hr : p.1 ≠ t.r) (ll : t.l ≠ s.l) (rl : t.r ≠ s.l) :
    Segment.score K t (lead s p hp s.left) =
      if endpoint t s.left then Segment.score K t s else 0 := by
  have h : ¬ endpoint t s.left := by
    rintro (e|e)
    · exact ll (congrArg Prod.fst e)
    · exact rl (congrArg Prod.fst e)
  rw [if_neg h,lead,if_pos rfl]
  refine score_zero K ?_ ?_ ?_ ?_ ?_
  · exact ll
  · exact hr.symm
  · exact hl.symm
  · exact rl
  intro x tx sx e
  have r : x < s.r := lt_of_le_of_lt sx.2 hp.2.1
  rcases joint_loc ht tx ⟨sx.1,r.le⟩ e with ⟨_,u⟩|⟨u,_⟩
  · exact h u
  · exact r.ne u

private lemma off_right (hp : interior s p) (ht : Segment.Joint t s b)
    (hl : p.1 ≠ t.l) (hr : p.1 ≠ t.r) (lr : t.l ≠ s.r) (rr : t.r ≠ s.r) :
    Segment.score K t (lead s p hp s.right) =
      if endpoint t s.right then Segment.score K t s else 0 := by
  have h : ¬ endpoint t s.right := by
    rintro (e|e)
    · exact lr (congrArg Prod.fst e)
    · exact rr (congrArg Prod.fst e)
  rw [if_neg h,lead,if_neg (ends_ne s)]
  refine score_zero K ?_ ?_ ?_ ?_ ?_
  · exact hl.symm
  · exact rr
  · exact lr
  · exact hr.symm
  intro x tx sx e
  have l : s.l < x := lt_of_lt_of_le hp.1 sx.1
  rcases joint_loc ht tx ⟨l.le,sx.2⟩ e with ⟨u,_⟩|⟨_,u⟩
  · exact l.ne' u
  · exact h u

lemma lead_joint (hp : interior s p) (ha : endpoint s a) (ht : Segment.Joint t s b)
    (hl : p.1 ≠ t.l) (hr : p.1 ≠ t.r) : Segment.score K t (lead s p hp a) =
      if endpoint t a then Segment.score K t s else 0 := by
  rcases ha with rfl|rfl
  · cases ht with
    | right e a _ =>
      rw [if_pos (show endpoint t s.left from .inl e),lead,if_pos rfl,commonLeft K e a]
      exact commonLeft K (f:=⟨s.l,p.1,s.slope,s.intercept,hp.1⟩) e hr.symm
    | left e a b =>
      have u : t.r = s.r := congrArg Prod.fst e
      exact off_left K hp (.left e a b) hl hr a (u.symm ▸ s.lt.ne')
    | first e =>
      have u : t.l = s.r := congrArg Prod.fst e
      have l : s.l < t.l := u.symm ▸ s.lt
      exact off_left K hp (.first e) hl hr l.ne' (l.trans t.lt).ne'
    | second e =>
      rw [if_pos (show endpoint t s.left from .inr e),lead,if_pos rfl,leftRayLast K e]
      exact leftRayLast K (f:=⟨s.l,p.1,s.slope,s.intercept,hp.1⟩) e
  · cases ht with
    | right e a b =>
      have u : t.l = s.l := congrArg Prod.fst e
      exact off_right K hp (.right e a b) hl hr (u.symm ▸ s.lt.ne) a
    | left e a b =>
      rw [if_pos (show endpoint t s.right from .inr e),lead,if_neg (ends_ne s),commonRight K e a b]
      exact commonRight K (f:=⟨p.1,s.r,s.slope,s.intercept,hp.2.1⟩) e hl.symm b
    | first e =>
      rw [if_pos (show endpoint t s.right from .inl e),lead,if_neg (ends_ne s),rightRayFirst K e]
      exact rightRayFirst K (f:=⟨p.1,s.r,s.slope,s.intercept,hp.2.1⟩) e
    | second e =>
      have u : t.r = s.l := congrArg Prod.fst e
      have l : t.r < s.r := u.symm ▸ s.lt
      exact off_right K hp (.second e) hl hr (t.lt.trans l).ne l.ne

#print axioms lead_clear
#print axioms lead_joint
#print axioms clear_no_meet
#print axioms joint_no_meet
end
end Harborth.BasePaper.Pencil.Spectrum
