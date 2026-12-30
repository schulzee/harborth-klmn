import Harborth.UpperBound.AffineArcs
import Harborth.Drawings.PairIndex

/-!
# The straight-line drawing
The segments of a placement in general position form a `Drawing`. It is good, its edges cross at
each common point, and its crossings and odd pairs are counted by `straightCrossings`. Results:
`straight_witness`, `general_witness`, `drawing_of_general`. Paper: `prop:upper`, `cor:rect`.
-/

namespace Harborth.Straight
noncomputable section
open Set Upper Formula Transport
open scoped Classical

def directions (p q r w : Point) : ℝ :=
  (q.1-p.1)*(w.2-r.2) - (q.2-p.2)*(w.1-r.1)

def segment (p q : Point) (s : unitInterval) := line p q s

lemma segment_extend (p q : Point) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    extend (segment p q) x = line p q x :=
  extend_val _ ⟨x,hx⟩

/-- Every proper intersection of two straight segments is topological. -/
theorem segment_cross {p q r w : Point} {s t : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (meet : line p q s = line r w t) (trans : directions p q r w ≠ 0) :
    CrossAt (extend (segment p q)) (extend (segment r w)) s t := by
  let R := min (min s (1-s)) (min t (1-t))
  have rp : 0 < R := lt_min (lt_min hs.1 (sub_pos.mpr hs.2)) (lt_min ht.1 (sub_pos.mpr ht.2))
  have bound : (R ≤ s ∧ R ≤ 1-s) ∧ (R ≤ t ∧ R ≤ 1-t) := by
    simp only [← le_min_iff]; exact le_rfl
  have left : around s R ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc (by linarith [bound.1.1]) (by linarith [bound.1.2])
  have right : around t R ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc (by linarith [bound.2.1]) (by linarith [bound.2.2])
  let k : Point → Point := fun z => line p q z.1 + line r w z.2 - line p q s
  refine ⟨R,rp,k,by unfold k line; fun_prop,?_,?_,?_⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ eq
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    simp only [k,line,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at a b
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (x-x') * directions p q r w = 0 from ?_)).resolve_right trans
      unfold directions
      linear_combination (w.2-r.2)*a - (w.1-r.1)*b
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (y-y') * directions p q r w = 0 from ?_)).resolve_right trans
      unfold directions
      linear_combination (q.1-p.1)*b - (q.2-p.2)*a
  · intro x hx
    simp [k,segment_extend p q (left hx),meet]
  · intro y hy
    simp [k,segment_extend r w (right hy)]

lemma directions_ne {p q r w : Point} {s t : ℝ}
    (meet : line p q s = line r w t) (ne : det p q r ≠ 0) :
    directions p q r w ≠ 0 := by
  have h : det p q (line r w t) = 0 := by rw [← meet,Upper.det_self]
  intro eq
  apply ne
  unfold directions at eq
  simp only [det,line] at h ⊢
  linear_combination h - t * eq

variable {l m n : ℕ} {f : Upper.Place l m n} {e d : Edge l m n}

lemma affine_injective (hf : Function.Injective f) :
    Function.Injective (Straight.affineArc f e) := by
  intro a b eq
  apply Subtype.ext
  by_contra ne
  have h₁ := congrArg Prod.fst eq
  have h₂ := congrArg Prod.snd eq
  simp only [Straight.affineArc,line] at h₁ h₂
  have ab : (a : ℝ) - b ≠ 0 := sub_ne_zero.mpr ne
  have e₁ : (f (ends e).1).1 = (f (ends e).2).1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((a : ℝ)-b) * _ = 0 from ?_)).resolve_left ab
    linear_combination -h₁
  have e₂ : (f (ends e).1).2 = (f (ends e).2).2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((a : ℝ)-b) * _ = 0 from ?_)).resolve_left ab
    linear_combination -h₂
  exact Straight.diff_ends e (hf (Prod.ext e₁ e₂))

lemma affine_sep (hf : Upper.Valid f) (ne : e ≠ d)
    {z : Point} (nv : z ∉ range f)
    (he : z ∈ range (Straight.affineArc f e)) (hd : z ∈ range (Straight.affineArc f d)) :
    Independent e d := by
  by_contra hn
  rcases Straight.affine_incident hf ne hn z he hd with a|a <;> exact nv ⟨_,a.symm⟩

lemma affine_interior {x : unitInterval} (nv : Straight.affineArc f e x ∉ range f) :
    (x : ℝ) ∈ Ioo (0:ℝ) 1 := by
  refine ⟨lt_of_le_of_ne x.property.1 ?_,lt_of_le_of_ne x.property.2 ?_⟩
  · intro eq; rw [show x = 0 from Subtype.ext eq.symm,Straight.affine_start] at nv
    exact nv (mem_range_self _)
  · intro eq; rw [show x = 1 from Subtype.ext eq,Straight.affine_finish] at nv
    exact nv (mem_range_self _)

/-- The drawing with straight segments. -/
def straight (hf : Upper.Valid f) (hg : Upper.General f) : Drawing l m n where
  pos := f
  inj := hf.1
  arc := Straight.affineArc f
  cont := by intro e; unfold Straight.affineArc line; fun_prop
  simple _ := affine_injective hf.1
  start := Straight.affine_start f
  finish := Straight.affine_finish f
  noVertex _ _ a b := Straight.affine_avoid hf a b
  finite _ _ ne := (Straight.affine_once hf ne).finite
  noTriple _ _ _ ne nd ng z nv he hd := by
    intro hk
    exact Straight.affine_no_triple hg (affine_sep hf ne nv he hd) (affine_sep hf nd nv hd hk)
      (affine_sep hf ng nv he hk) z he hd hk

variable (hf : Upper.Valid f) (hg : Upper.General f)

theorem straight_good : (straight hf hg).Good := by
  constructor
  · intro e d ne ns
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨⟨he,hd⟩,nv⟩
    exact ns (affine_sep hf ne nv he hd)
  · intro e d sep _ ha _ hb
    exact Straight.affine_once hf (Drawing.independent_ne sep) ha.1 hb.1

theorem straight_transverse : (straight hf hg).Transverse := by
  intro e d ne x y eq nv
  have sep := affine_sep hf (e := e) (d := d) ne nv ⟨x,rfl⟩ ⟨y,eq.symm⟩
  have nv₁ : Straight.affineArc f e x ∉ range f := nv
  have eq₁ : Straight.affineArc f e x = Straight.affineArc f d y := eq
  have nv' : Straight.affineArc f d y ∉ range f := eq₁ ▸ nv₁
  exact segment_cross (p := f (ends e).1) (q := f (ends e).2)
    (r := f (ends d).1) (w := f (ends d).2) (affine_interior nv₁) (affine_interior nv') eq₁
    (directions_ne eq (hf.2 _ _ _ (Upper.edge_color e) sep.1.symm sep.2.2.1.symm))

/-- Independent edges have one common point if the segments meet, and none otherwise. -/
lemma straight_meetings (sep : Independent e d) :
    ((straight hf hg).meetings e d).ncard =
      if Meet (f (ends e).1) (f (ends e).2) (f (ends d).1) (f (ends d).2) then 1 else 0 := by
  let D := straight hf hg
  have sub : (D.meetings e d).Subsingleton := (straight_good hf hg).2 e d sep
  have cross := Straight.affine_cross hf sep
  rw [not_disjoint_iff] at cross
  split
  · next hm =>
    obtain ⟨z,he,hd⟩ := cross.mpr hm
    have mem : z ∈ D.meetings e d := ⟨⟨he,hd⟩,D.not_vertex sep he hd⟩
    rw [sub.eq_singleton_of_mem mem,ncard_singleton]
  · next hm =>
    have empty : D.meetings e d = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun z hz => hm (cross.mp ⟨z,hz.1⟩))
    rw [empty,ncard_empty]

theorem straight_crossings : (straight hf hg).crossings = straightCrossings f := by
  unfold Drawing.crossings straightCrossings
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases sep : Independent e d
  · rw [if_neg (Drawing.independent_ne sep),straight_meetings hf hg sep]
    simp only [sep,true_and]
  · have nn : ¬(Independent e d ∧ Meet (f (ends e).1) (f (ends e).2) (f (ends d).1) (f (ends d).2)) :=
      fun h => sep h.1
    rw [if_neg nn]
    split
    · rfl
    · next ne => rw [(straight_good hf hg).1 e d ne sep,ncard_empty]

theorem straight_odd : (straight hf hg).oddPairs = straightCrossings f := by
  unfold Drawing.oddPairs straightCrossings
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases sep : Independent e d
  · rw [straight_meetings hf hg sep]
    simp only [sep,true_and]
    split <;> simp
  · have nn : ¬(Independent e d ∧ Meet (f (ends e).1) (f (ends e).2) (f (ends d).1) (f (ends d).2)) :=
      fun h => sep h.1
    have no : ¬(Independent e d ∧ ((straight hf hg).meetings e d).ncard % 2 = 1) := fun h => sep h.1
    rw [if_neg nn,if_neg no]

end
end Harborth.Straight

namespace Harborth
open Straight
variable {l m n : ℕ}

/-- A straight-line drawing with `H l m n` crossings. It is good, and its edges cross at each
common point. -/
theorem straight_witness (l m n : ℕ) :
    ∃ D : Drawing l m n, D.Good ∧ D.Transverse ∧ D.crossings = H l m n ∧ D.oddPairs = H l m n := by
  obtain ⟨f,hf,hg,h⟩ := Upper.witness l m n
  exact ⟨straight hf hg,straight_good hf hg,straight_transverse hf hg,
    (straight_crossings hf hg).trans h,(straight_odd hf hg).trans h⟩

/-- Vertices in general position with `H l m n` crossings of the segments. -/
theorem general_witness (l m n : ℕ) :
    ∃ f : Vertex l m n → Point, GeneralPosition f ∧ straightCrossings f = H l m n := by
  obtain ⟨f,hf,hg,h⟩ := Upper.witness l m n
  exact ⟨f,⟨hf.1,hg.1⟩,h⟩

theorem valid_of_general {f : Vertex l m n → Point} (h : GeneralPosition f) : Upper.Valid f := by
  refine ⟨h.1, fun u v w huv hu hv => ?_⟩
  have uv : u ≠ v := fun e => huv (e ▸ rfl)
  let i : Fin 3 ↪ Vertex l m n := ⟨![u, v, w], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one]⟩
  exact h.2 i

/-- For vertices in general position some drawing has the same number of crossings as the
segments: move the vertices a little, so that no three segments have a common point. -/
theorem drawing_of_general {f : Vertex l m n → Point} (h : GeneralPosition f) :
    ∃ D : Drawing l m n, D.crossings = straightCrossings f := by
  have hf := valid_of_general h
  obtain ⟨g,vg,gg,eq⟩ := Upper.perturb hf
  exact ⟨straight vg gg,by
    rw [straight_crossings vg gg,Upper.crossings_eq vg,eq,Upper.crossings_eq hf]⟩

end Harborth
