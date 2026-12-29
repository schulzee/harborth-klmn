import Even47FanSpin

namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Harborth.TripArc Filter Topology
noncomputable section
variable {l m n : ℕ} {D : Drawing l m n}

def cVertex (v : Fin n) : Upper.V l m n := .inr (.inr v)
def center (D : Drawing l m n) (v : Fin n) := D.pos (cVertex v)

lemma old_inj {p q : Port l m} {v w : Fin n}
    (e : oldStar p v = oldStar q w) : p = q ∧ v = w := by
  cases p <;> cases q <;> simp [oldStar] at * <;> tauto

lemma at_center {v : Fin n} {e : Edge l m n} (h : center D v ∈ Set.range (D.arc e)) :
    ∃ p, e = oldStar p v := by
  have h₁ : cVertex v = (Upper.ends e).1 ∨ cVertex v = (Upper.ends e).2 :=
    or_iff_not_imp_left.mpr fun a => by_contra fun b => D.noVertex e _ a b h
  rcases e with ⟨a,b⟩|⟨b,w⟩|⟨w,a⟩ <;> simp [cVertex,Upper.ends] at h₁
  · subst w; exact ⟨.inr b,rfl⟩
  subst w; exact ⟨.inl a,rfl⟩

lemma same_center {v : Fin n} {p q : Port l m} {x : Point}
    (a : x ∈ Set.range (D.arc (oldStar p v))) (b : x ∈ Set.range (D.arc (oldStar q v)))
    (ne : p ≠ q) : x = center D v := by
  have diff : oldStar p v ≠ oldStar q v := fun h => ne (old_inj h).1
  have inc : ¬ Separate (oldStar p v) (oldStar q v) := by
    cases p <;> cases q <;> simp [Separate,oldStar,Upper.ends]
  have h := D.incident _ _ diff inc x a b
  have k := D.incident _ _ diff.symm
    (by cases p <;> cases q <;> simp [Separate,oldStar,Upper.ends]) x b a
  cases p <;> cases q <;> simp [center,cVertex,oldStar,Upper.ends] at ne h k ⊢ <;>
    rcases h with rfl|rfl <;> simp [D.inj.eq_iff,ne] at k ⊢

structure Spoke (D : Drawing l m n) (v : Fin n) (p : Port l m) (d : Point) : Prop where
  nz : d ≠ 0
  seg : Seg (center D v) (center D v + d) ⊆ Set.range (D.arc (oldStar p v))
  germ : ∀ᶠ x in 𝓝 (center D v), x ∈ Set.range (D.arc (oldStar p v)) → On (center D v) d x

lemma spoke_start {c : Point} {f : unitInterval → Point}
    (cf : Continuous f) (fi : Function.Injective f) {a : unitInterval} (h : 0 < a) (e : f 0 = c)
    (s : Seg (f 0) (f a) = f '' Set.Icc 0 a) :
    f a - c ≠ 0 ∧ Seg c (c + (f a-c)) ⊆ Set.range f ∧
      ∀ᶠ x in 𝓝 c, x ∈ Set.range f → On c (f a-c) x := by
  subst c
  refine ⟨sub_ne_zero.mpr (fi.ne h.ne'),by rw [add_sub_cancel,s]; exact Set.image_subset_range _ _,?_⟩
  have z : f 0 ∉ f '' Set.Ici a := by rintro ⟨t,m,eq⟩; exact h.not_ge ((show a ≤ t from m).trans_eq (fi eq))
  filter_upwards [(isClosed_Ici.isCompact.image cf).isClosed.isOpen_compl.mem_nhds z] with x hz hx
  obtain ⟨t,rfl⟩ := hx
  apply on_of_seg
  rw [s]
  exact ⟨t,⟨unitInterval.nonneg _,le_of_not_ge fun k => hz ⟨t,k,rfl⟩⟩,rfl⟩

lemma spoke_finish {c : Point} {f : unitInterval → Point}
    (cf : Continuous f) (fi : Function.Injective f) {a : unitInterval} (h : a < 1) (e : f 1 = c)
    (s : Seg (f a) (f 1) = f '' Set.Icc a 1) :
    f a - c ≠ 0 ∧ Seg c (c + (f a-c)) ⊆ Set.range f ∧
      ∀ᶠ x in 𝓝 c, x ∈ Set.range f → On c (f a-c) x := by
  subst c
  refine ⟨sub_ne_zero.mpr (fi.ne h.ne),?_,?_⟩
  · rw [add_sub_cancel,Seg,segment_symm,← Seg,s]
    exact Set.image_subset_range _ _
  have z : f 1 ∉ f '' Set.Iic a := by rintro ⟨t,m,eq⟩; exact h.not_ge ((fi eq).symm.le.trans m)
  filter_upwards [(isClosed_Iic.isCompact.image cf).isClosed.isOpen_compl.mem_nhds z] with x hz hx
  obtain ⟨t,rfl⟩ := hx
  apply on_of_seg
  rw [Seg,segment_symm,← Seg,s]
  exact ⟨t,⟨le_of_not_ge fun k => hz ⟨t,k,rfl⟩,unitInterval.le_one _⟩,rfl⟩

theorem spokes (poly : D.asOrdinary.Polygonal) (st : D.asOrdinary.StraightMeetings) :
    ∃ d : Fin n → Port l m → Point, ∀ v p, Spoke D v p (d v p) := by
  obtain ⟨_,M,ch⟩ := choose_chords poly st
  have aux (v : Fin n) (p : Port l m) : ∃ d, Spoke D v p d := by
    let e := oldStar p v
    rcases p with i|j
    · let f := oldStar (.inl i : Port l m) v
      have k := spoke_start (D.cont f) (D.simple f)
        (show 0 < start M f from ((M f).right (initial _ f) zero_lt_one).1)
        (show D.arc f 0 = center D v from D.start f) (initial_segment ch f)
      exact ⟨_,k.1,k.2.1,k.2.2⟩
    let f := oldStar (.inr j : Port l m) v
    have k := spoke_finish (D.cont f) (D.simple f)
      (show stop M f < 1 from ((M f).left (final _ f) zero_lt_one).2)
      (show D.arc f 1 = center D v from D.finish f) (final_segment ch f)
    exact ⟨_,k.1,k.2.1,k.2.2⟩
  choose d h using aux
  exact ⟨d,h⟩

#print axioms spokes


lemma radial_seg {c d : Point} (h : d ≠ 0) {r : ℝ} (hr : 0 < r) (k : r ≤ rad d) :
    c + polar r (heading d) ∈ Seg c (c+d) := by
  have a := rad_pos h
  have identity : polar r (heading d) = (r / rad d) • d := by
    calc
      _ = polar ((r / rad d)*rad d) (heading d) := by rw [div_mul_cancel₀ _ a.ne']
      _ = _ := by rw [polar_scale,polar_back]
  rw [Seg,segment_eq_image']
  exact ⟨r / rad d,⟨(div_pos hr a).le,(div_le_one a).mpr k⟩,by rw [identity,add_sub_cancel_left]⟩

lemma direction_inj {v : Fin n} {d : Port l m → Point} (s : ∀ p, Spoke D v p (d p)) :
    Function.Injective (heading ∘ d) := by
  intro p q eq
  change heading (d p) = heading (d q) at eq
  let r := min (rad (d p)) (rad (d q))
  have pos : 0 < r := lt_min (rad_pos (s p).nz) (rad_pos (s q).nz)
  have a := (s p).seg (radial_seg (s p).nz pos (min_le_left ..))
  have b := (s q).seg (radial_seg (s q).nz pos (min_le_right ..))
  rw [eq] at a
  by_contra ne
  have e := same_center a b ne
  have h : polar r (heading (d q)) = 0 := add_left_cancel (e.trans (add_zero _).symm)
  exact pos.ne' ((rad_polar _ _ pos.le).symm.trans ((rad_zero _).mpr h))

structure Disks (D : Drawing l m n) (d : Fin n → Port l m → Point) (R : Fin n → ℝ) : Prop where
  pos : ∀ v, 0 < R v
  ray : ∀ v p x, rad (x-center D v) ≤ R v → x ∈ Set.range (D.arc (oldStar p v)) →
    On (center D v) (d v p) x
  own : ∀ v e x, rad (x-center D v) ≤ R v → x ∈ Set.range (D.arc e) → ∃ p, e = oldStar p v
  single : ∀ v i, rad (D.pos i-center D v) ≤ R v → i = cVertex v
  apart : ∀ v w x, rad (x-center D v) ≤ R v → rad (x-center D w) ≤ R w → v = w

lemma disk_near (c : Point) {r : ℝ} (h : 0 < r) :
    ∀ᶠ x in 𝓝 c, rad (x-c) < r := by
  have f : Continuous (fun x => rad (x-c)) := by fun_prop
  exact (isOpen_lt f continuous_const).eventually_mem
    (by simpa [(rad_zero 0).mpr rfl] using h : rad (c-c) < r)

theorem choose_disks {d : Fin n → Port l m → Point} (s : ∀ v p, Spoke D v p (d v p)) :
    ∃ R, Disks D d R := by
  have pair : Pairwise fun v w => Disjoint ({center D v} : Set Point) {center D w} := by
    intro v w ne
    simp [center,cVertex,D.inj.eq_iff,ne]
  obtain ⟨V,hV,dis⟩ := Harborth.Arc.Disks.corridors (S:=fun v => {center D v})
    (fun _ => isCompact_singleton) pair (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
    (K:=fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Set.disjoint_empty _)
  have active (v : Fin n) (e : Edge l m n) :
      ∀ᶠ x in 𝓝 (center D v), x ∈ Set.range (D.arc e) → ∃ p, e = oldStar p v := by
    by_cases h : center D v ∈ Set.range (D.arc e)
    · exact Eventually.of_forall fun _ _ => at_center h
    filter_upwards [(isCompact_range (D.cont e)).isClosed.isOpen_compl.mem_nhds h] with x h k
    exact (h k).elim
  have single (v : Fin n) (i : Upper.V l m n) :
      ∀ᶠ x in 𝓝 (center D v), x = D.pos i → i = cVertex v := by
    by_cases h : i = cVertex v
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show center D v ∉ ({D.pos i} : Set Point) from D.inj.ne (Ne.symm h))] with x h k
    exact (h k).elim
  let W (v : Fin n) := {x | x ∈ V v ∧
    (∀ p, x ∈ Set.range (D.arc (oldStar p v)) → On (center D v) (d v p) x) ∧
    (∀ e, x ∈ Set.range (D.arc e) → ∃ p, e = oldStar p v) ∧
    (∀ i, x = D.pos i → i = cVertex v)}
  have near (v) : W v ∈ 𝓝 (center D v) :=
    ((hV v).1.eventually_mem ((hV v).2.1 rfl)).and ((eventually_all.mpr fun p => (s v p).germ).and
      ((eventually_all.mpr (active v)).and (eventually_all.mpr (single v))))
  choose R pos k using fun v => radius_near (near v)
  refine ⟨R,pos,fun v p x h => (k v x h).2.1 p,fun v e x h => (k v x h).2.2.1 e,
    fun v i h => (k v _ h).2.2.2 i rfl,?_⟩
  intro v w x a b
  exact by_contra fun ne => Set.disjoint_left.mp (dis ne)
    (subset_closure (k v _ a).1) (subset_closure (k w _ b).1)

#print axioms direction_inj
#print axioms choose_disks
end
end Harborth.Even47.Fan
