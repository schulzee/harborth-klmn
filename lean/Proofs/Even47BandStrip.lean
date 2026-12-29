import Even47BandWindow

/-! Keep a straight segment about every old crossing inside a family
of parallel polygonal paths. Each retained segment may move independently
at its two ends. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.TripArc Harborth.TripArc.Ordinary Harborth.Arc.Disks Filter Topology
noncomputable section

def SegmentAt (p x y : Point) (F : ℝ → Set Point) : Prop :=
  ∃ u v, left x y u ∧ left x y v ∧ ∃ W ∈ 𝓝 p, ∀ᶠ t in 𝓝 0,
    shifted x y u v t ⊆ F t ∧ F t ∩ W ⊆ shifted x y u v t

theorem SegmentAt.extend {p x y a b u v : Point} {F G : ℝ → Set Point} {S : Set Point}
    (s : SegmentAt p x y F) (h : Bundle a b S u v G) (off : p ∉ S) :
    SegmentAt p x y (fun t => F t ∪ G t) := by
  obtain ⟨r,w,l,k,W,mem,near⟩ := s
  obtain ⟨V,m,g⟩ := h.avoid off
  refine ⟨r,w,l,k,W ∩ V,inter_mem mem m,?_⟩
  filter_upwards [near,g] with t hl d
  refine ⟨hl.1.trans Set.subset_union_left,?_⟩
  rintro z ⟨hz,w,v⟩
  exact hl.2 ⟨hz.resolve_right (Set.disjoint_left.mp d v),w⟩

variable {l m n : ℕ} {D : Ordinary l m n} {U : D.Sites} {M : D.Windows U}
  {e : Edge l m n} {a b c : unitInterval}

def Tracks (M : D.Windows U) (e : Edge l m n) (a b : unitInterval) (F : ℝ → Set Point) : Prop :=
  ∀ i : D.Label e, a < i.val → i.val < b →
    SegmentAt (D.arc e i.val) (before M e i) (after M e i) F

def Strip (M : D.Windows U) (e : Edge l m n) (a b : unitInterval) : Prop :=
  ∃ x y : Point, D.arc e a ≠ x ∧ y ≠ D.arc e b ∧
    Seg (D.arc e a) x ⊆ D.arc e '' Set.Icc a b ∧
    Seg y (D.arc e b) ⊆ D.arc e '' Set.Icc a b ∧
    ∀ u v, left (D.arc e a) x u → left y (D.arc e b) v →
      ∃ F, Bundle (D.arc e a) (D.arc e b) (D.arc e '' Set.Icc a b) u v F ∧ Tracks M e a b F

lemma no_mark (M : D.Windows U) (e : Edge l m n) (i j : D.Label e)
    (h : (M e).a i ≤ j.val) (k : j.val ≤ (M e).b i) : i = j := by
  by_contra ne
  exact Set.disjoint_left.mp ((M e).separate ne) ⟨_,⟨h,k⟩,rfl⟩ ⟨_,(M e).contains j,rfl⟩

theorem chord_strip (h : Chords M) (i : D.Label e) :
    Strip M e ((M e).a i) ((M e).b i) := by
  have ne := (D.simple e).ne ((M e).length i).ne
  refine ⟨_,_,ne,ne,(h e i).le,(h e i).le,?_⟩
  intro u v r s
  have H := segment_bundle r s
  refine ⟨shifted (before M e i) (after M e i) u v,?_,?_⟩
  · rw [← h e i]; exact H
  intro j a b
  obtain rfl := no_mark M e i j a.le b.le
  exact ⟨u,v,r,s,Set.univ,univ_mem,Eventually.of_forall fun _ =>
    ⟨Set.Subset.rfl,Set.inter_subset_left⟩⟩

lemma intervals_meet (D : Ordinary l m n) (e : Edge l m n) {p : Point}
    (h : p ∈ D.arc e '' Set.Icc a b) (k : p ∈ D.arc e '' Set.Icc b c) : p = D.arc e b := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,eq⟩ := k
  exact congrArg _ (hi.2.antisymm (hj.1.trans_eq (D.simple e eq)))

theorem Strip.join (ab : a < b) (bc : b < c) (free : ∀ i : D.Label e, i.val ≠ b)
    (L : Strip M e a b) (R : Strip M e b c) : Strip M e a c := by
  obtain ⟨x,y,hx,hy,px,py,g⟩ := L
  obtain ⟨r,s,hr,hs,pr,ps,h⟩ := R
  obtain ⟨v,l,k⟩ := bend hy hr (fun _ i j => intervals_meet D e (py i) (pr j))
  have union : D.arc e '' Set.Icc a b ∪ D.arc e '' Set.Icc b c = D.arc e '' Set.Icc a c := by
    rw [← Set.image_union,Set.Icc_union_Icc_eq_Icc ab.le bc.le]
  refine ⟨x,s,hx,hs,px.trans (by rw [← union]; exact Set.subset_union_left),
    ps.trans (by rw [← union]; exact Set.subset_union_right),?_⟩
  intro u w hu hw
  obtain ⟨F,A,P⟩ := g u v hu l
  obtain ⟨G,B,Q⟩ := h v w k hw
  refine ⟨fun t => F t ∪ G t,?_,?_⟩
  · rw [← union]
    exact A.join B (left_ne l) fun _ i j => intervals_meet D e i j
  intro i ai ic
  rcases lt_or_gt_of_ne (free i) with lt|lt
  · apply (P i ai lt).extend B
    rintro ⟨j,m,eq⟩
    exact lt.not_ge (m.1.trans_eq (D.simple e eq))
  simp only [Set.union_comm (F _) (G _)]
  apply (Q i lt ic).extend A
  rintro ⟨j,m,eq⟩
  exact lt.not_ge ((D.simple e eq).symm.le.trans m.2)

#print axioms chord_strip
#print axioms Strip.join


lemma free_a (M : D.Windows U) (e : Edge l m n) (i : D.Label e) (h : 0 < i.val) :
    ∀ j : D.Label e, j.val ≠ (M e).a i := by
  intro j eq
  obtain rfl := no_mark M e i j eq.ge (eq.le.trans ((M e).length i).le)
  exact ((M e).left i h).2.ne' eq

lemma free_b (M : D.Windows U) (e : Edge l m n) (i : D.Label e) (h : i.val < 1) :
    ∀ j : D.Label e, j.val ≠ (M e).b i := by
  intro j eq
  obtain rfl := no_mark M e i j (((M e).length i).le.trans eq.ge) eq.le
  exact ((M e).right i h).1.ne eq

theorem gap_strip (poly : D.Polygonal) (M : D.Windows U) (i j : D.Label e)
    (h : Consecutive (D.time e) i j) :
    Strip M e ((M e).b i) ((M e).a j) := by
  obtain ⟨x,y,hx,hy,s,t,g⟩ := polygon_bundle (middle_polygon poly M ⟨e,⟨(i,j),h⟩⟩)
  refine ⟨x,y,hx,hy,s,t,?_⟩
  intro u v hu hv
  obtain ⟨F,k⟩ := g u v hu hv
  refine ⟨F,k,?_⟩
  intro r a b
  rcases h.2 r with l|l
  · exact (a.not_ge (l.trans ((M e).contains i).2)).elim
  exact (b.not_ge (((M e).contains j).1.trans l)).elim

theorem strip_between (poly : D.Polygonal) (ch : Chords M) (i j : D.Label e)
    (ij : i.val < j.val) : Strip M e ((M e).b i) ((M e).a j) := by
  let _ := Fintype.ofFinite (D.Label e)
  let T := fun r : D.Label e => Finset.univ.filter (fun q : D.Label e => q.val ≤ r.val)
  suffices h : ∀ k, ∀ r : D.Label e, i.val < r.val → (T r).card ≤ k →
      Strip M e ((M e).b i) ((M e).a r) from h _ j ij le_rfl
  intro k
  induction k with
  | zero =>
    intro r _ size
    have : 0 < (T r).card := Finset.card_pos.mpr ⟨r,by simp [T]⟩
    omega
  | succ k ih =>
    intro r ir size
    obtain ⟨q,hq⟩ := take_last (t:=D.time e) (a:=i) (b:=r) ir
    have qr : q.val < r.val := hq.1
    have iq : i.val ≤ q.val := (hq.2 i).resolve_right ir.not_ge
    rcases iq.eq_or_lt with eq|lt
    · obtain rfl := Subtype.ext eq
      exact gap_strip poly M i r hq
    have smaller : (T q).card < (T r).card := by
      apply Finset.card_lt_card
      refine ⟨fun j h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.trans qr.le⟩,?_⟩
      exact fun a => qr.not_ge (Finset.mem_filter.mp (a (show r ∈ T r by simp [T]))).2
    have a := (M e).gap i q lt
    have b := (M e).length q
    have c := (M e).gap q r qr
    have lo : 0 < q.val := (show 0 ≤ i.val from unitInterval.nonneg _).trans_lt lt
    have hi : q.val < 1 := qr.trans_le (unitInterval.le_one _)
    exact Strip.join (a.trans b) c (free_b M e q hi)
      (Strip.join a b (free_a M e q lo) (ih q lt (by omega)) (chord_strip ch q))
      (gap_strip poly M q r hq)

def initial (D : Ordinary l m n) (e : Edge l m n) : D.Label e := ⟨0,.inl rfl⟩
def final (D : Ordinary l m n) (e : Edge l m n) : D.Label e := ⟨1,.inr (.inl rfl)⟩

theorem trimmed (poly : D.Polygonal) (ch : Chords M) (e : Edge l m n) :
    Strip M e ((M e).b (initial D e)) ((M e).a (final D e)) :=
  strip_between poly ch _ _ zero_lt_one

#print axioms trimmed
end
end Harborth.Even47.Band
