import Even47BandStrip

/-! Two trimmed families at a crossing. Every pair of sufficiently
nearby strands crosses once, transversely, and nowhere else. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.TripArc Harborth.TripArc.Ordinary Harborth.Arc.Disks Filter Topology
noncomputable section
variable {a b c d u v w z : Point} {S T : Set Point} {F G : ℝ → Set Point}

theorem nearby (A : Bundle a b S u v F) (B : Bundle c d T w z G)
    {O : Set Point} (op : IsOpen O) (h : S ∩ T ⊆ O) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (0,0), F r.1 ∩ G r.2 ⊆ O := by
  have sub : S ⊆ Tᶜ ∪ O := by
    intro p hp
    by_cases t : p ∈ T
    · exact .inr (h ⟨hp,t⟩)
    exact .inl t
  obtain ⟨K,oK,sK,cK⟩ := normal_exists_closure_subset (closed_polygon A.original)
    ((closed_polygon B.original).isOpen_compl.union op) sub
  have Tsub : T ⊆ (closure K)ᶜ ∪ O := by
    intro p hp
    by_cases k : p ∈ closure K
    · exact .inr ((cK k).resolve_left (fun a => a hp))
    exact .inl k
  have l : Tendsto Prod.fst (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) := continuous_fst.continuousAt
  have r : Tendsto Prod.snd (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [l.eventually (A.small K oK sK),
    r.eventually (B.small _ (isClosed_closure.isOpen_compl.union op) Tsub)] with p f g q m
  exact (g m.2).resolve_left (fun k => k (subset_closure (f m.1)))

def TransverseAt (S T : Set Point) (x : Point) : Prop :=
  ∃ p q i j, Cross p q i j ∧ ∀ᶠ y in 𝓝 x,
    (y ∈ S ↔ y ∈ Seg p q) ∧ (y ∈ T ↔ y ∈ Seg i j)

theorem controlled_crossing (A : Bundle a b S u v F) (B : Bundle c d T w z G)
    {x p q i j : Point} (only : S ∩ T ⊆ {x})
    (f : SegmentAt x p q F) (g : SegmentAt x i j G) (meet : Cross p q i j) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (0,0),
      ∃ y, F r.1 ∩ G r.2 = {y} ∧ TransverseAt (F r.1) (G r.2) y := by
  obtain ⟨u₁,v₁,_,_,V,hV,h⟩ := f
  obtain ⟨u₂,v₂,_,_,W,hW,k⟩ := g
  obtain ⟨O,sub,op,xo⟩ := mem_nhds_iff.mp (inter_mem hV hW)
  have l : Tendsto Prod.fst (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) := continuous_fst.continuousAt
  have r : Tendsto Prod.snd (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [l.eventually h,r.eventually k,cross_near meet u₁ v₁ u₂ v₂,
    nearby A B op (only.trans (Set.singleton_subset_iff.mpr xo))] with t s d e m
  obtain ⟨y,hy,_⟩ := unique_chord e
  have yo := m (Set.inter_subset_inter s.1 d.1 (show y ∈ _ ∩ _ by unfold shifted Seg; rw [hy]; exact rfl))
  refine ⟨y,?_,_,_,_,_,e,?_⟩
  · rw [← hy]
    refine Set.Subset.antisymm ?_ (Set.inter_subset_inter s.1 d.1)
    exact fun _ a => ⟨s.2 ⟨a.1,(sub (m a)).1⟩,d.2 ⟨a.2,(sub (m a)).2⟩⟩
  filter_upwards [op.mem_nhds yo] with i io
  exact ⟨⟨fun a => s.2 ⟨a,(sub io).1⟩,fun a => s.1 a⟩,
    ⟨fun a => d.2 ⟨a,(sub io).2⟩,fun a => d.1 a⟩⟩

#print axioms controlled_crossing


variable {l m n : ℕ} {D : Ordinary l m n} {U : D.Sites} {M : D.Windows U}
  {e f g : Edge l m n}

def start (M : D.Windows U) (e : Edge l m n) := (M e).b (initial D e)
def stop (M : D.Windows U) (e : Edge l m n) := (M e).a (final D e)
def body (M : D.Windows U) (e : Edge l m n) := D.arc e '' Set.Icc (start M e) (stop M e)

lemma start_lt_stop (M : D.Windows U) (e : Edge l m n) : start M e < stop M e :=
  (M e).gap _ _ zero_lt_one

lemma initial_segment (ch : Chords M) (e : Edge l m n) :
    Seg (D.arc e 0) (D.arc e (start M e)) = D.arc e '' Set.Icc 0 (start M e) := by
  have h := ch e (initial D e)
  unfold before after at h
  rw [(M e).start (initial D e) rfl] at h
  exact h

lemma final_segment (ch : Chords M) (e : Edge l m n) :
    Seg (D.arc e (stop M e)) (D.arc e 1) = D.arc e '' Set.Icc (stop M e) 1 := by
  have h := ch e (final D e)
  unfold before after at h
  rw [(M e).finish (final D e) rfl] at h
  exact h

structure Lanes (M : D.Windows U) (e : Edge l m n) where
  first : Point
  last : Point
  family : ℝ → Set Point
  begin_left : left (D.arc e 0) (D.arc e (start M e)) first
  end_left : left (D.arc e (stop M e)) (D.arc e 1) last
  bundle : Bundle (D.arc e (start M e)) (D.arc e (stop M e)) (body M e) first last family
  straight : Tracks M e (start M e) (stop M e) family

theorem lanes (poly : D.Polygonal) (ch : Chords M) (e : Edge l m n) :
    Nonempty (Lanes M e) := by
  obtain ⟨x,y,hx,hy,A,B,h⟩ := trimmed poly ch e
  have lo : 0 < start M e := ((M e).right (initial D e) zero_lt_one).1
  have hi : stop M e < 1 := ((M e).left (final D e) zero_lt_one).2
  obtain ⟨u,h₁,h₂⟩ := bend ((D.simple e).ne lo.ne) hx (by
    intro p m k
    rw [initial_segment ch] at m
    exact intervals_meet D e m (A k))
  obtain ⟨v,h₃,h₄⟩ := bend hy ((D.simple e).ne hi.ne) (by
    intro p m k
    change p ∈ Seg (D.arc e (stop M e)) (D.arc e 1) at k
    rw [final_segment ch] at k
    exact intervals_meet D e (B m) k)
  obtain ⟨F,b,s⟩ := h u v h₂ h₃
  exact ⟨⟨u,v,F,h₁,h₄,b,s⟩⟩

lemma body_safe (M : D.Windows U) {p : Point} (h : p ∈ body M e) : p ∉ Set.range D.pos := by
  rintro ⟨i,rfl⟩
  obtain ⟨t,ht,eq⟩ := h
  have lo : 0 < start M e := ((M e).right (initial D e) zero_lt_one).1
  have hi : stop M e < 1 := ((M e).left (final D e) zero_lt_one).2
  apply D.noVertex e i _ _ ⟨t,eq⟩
  · rintro rfl
    exact (lo.trans_le ht.1).ne' (D.simple e (eq.trans (D.start e).symm))
  rintro rfl
  exact (ht.2.trans_lt hi).ne (D.simple e (eq.trans (D.finish e).symm))

lemma mark_inside (M : D.Windows U) (i : D.Label e) (nv : D.arc e i.val ∉ Set.range D.pos) :
    start M e < i.val ∧ i.val < stop M e := by
  have lo : 0 < i.val := lt_of_le_of_ne (unitInterval.nonneg _) (fun h =>
    nv ⟨_,(D.start e).symm.trans (congrArg (D.arc e) h)⟩)
  have hi : i.val < 1 := lt_of_le_of_ne (unitInterval.le_one _) (fun h =>
    nv ⟨_,(D.finish e).symm.trans (congrArg (D.arc e) h.symm)⟩)
  exact ⟨((M e).gap (initial D e) i lo).trans_le ((M e).contains i).1,
    ((M e).contains i).2.trans_lt ((M e).gap i (final D e) hi)⟩

lemma body_meets (M : D.Windows U) : body M e ∩ body M f ⊆ D.meetings e f :=
  fun _ h => ⟨⟨Set.image_subset_range _ _ h.1,Set.image_subset_range _ _ h.2⟩,body_safe M h.1⟩

theorem cross_lanes (ch : Chords M) (red : D.Reduced) (A : Lanes M e) (B : Lanes M f)
    (ne : e ≠ f) {p : Point} (m : p ∈ D.meetings e f) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (0,0), ∃ y, A.family r.1 ∩ B.family r.2 = {y} ∧
      TransverseAt (A.family r.1) (B.family r.2) y := by
  have sep : Separate e f := by
    by_contra h
    rw [red.clean e f ne h] at m
    exact m
  obtain ⟨a,rfl⟩ := m.1.1
  obtain ⟨b,eq⟩ := m.1.2
  let i : D.Label e := ⟨a,.inr (.inr ⟨f,ne,m.1.2⟩)⟩
  let j : D.Label f := ⟨b,.inr (.inr ⟨e,ne.symm,⟨a,eq.symm⟩⟩)⟩
  have h := mark_inside M i m.2
  have k := mark_inside M j (show D.arc f b ∉ Set.range D.pos by rw [eq]; exact m.2)
  have s := B.straight j k.1 k.2
  change SegmentAt (D.arc f b) _ _ _ at s
  rw [eq] at s
  exact controlled_crossing A.bundle B.bundle
    (fun _ z => red.once e f sep (body_meets M z) m) (A.straight i h.1 h.2) s
    (ch.cross red sep i j eq.symm)

theorem no_cross_lanes (A : Lanes M e) (B : Lanes M f) (none : D.meetings e f = ∅) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (0,0), Disjoint (A.family r.1) (B.family r.2) := by
  have h : body M e ∩ body M f ⊆ ∅ := none ▸ body_meets M
  filter_upwards [nearby A.bundle B.bundle isOpen_empty h] with t k
  exact Set.disjoint_left.mpr fun _ a b => k ⟨a,b⟩

#print axioms lanes
#print axioms cross_lanes
#print axioms no_cross_lanes
end
end Harborth.Even47.Band
