import Even47FanSegments
namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Harborth.TripArc Filter Topology
open Harborth.TripArc.Ordinary Harborth.TripArc.Cut Harborth.Arc.Disks
noncomputable section
variable {l m n t : ℕ} {D : Drawing l m n} {L : Fin n → Layout l m}
  {U : D.asOrdinary.Sites} {M : D.asOrdinary.Windows U} {A : ∀ e, Lanes M e}

variable {e f : Edge l m n} {b d : Bool} {x y z : Point}
lemma window_param (ch : Chords M) (e : Edge l m n) (b : Bool) :
    window M e b = D.arc e '' (if b then Set.Icc (stop M e) 1 else Set.Icc 0 (start M e)) := by
  cases b
  · change Seg (D.pos (Upper.ends e).1) (D.arc e (start M e)) = _
    rw [← D.start]
    exact initial_segment ch e
  change Seg (D.pos (Upper.ends e).2) (D.arc e (stop M e)) = _
  rw [← D.finish,Seg,segment_symm]
  exact final_segment ch e

lemma window_vertex {x' : Upper.V l m n} (ch : Chords M) (h : D.pos x' ∈ window M e b) :
    x' = foot e b := by
  rw [window_param ch] at h
  obtain ⟨u,hu,eq⟩ := h
  have k : x' = (Upper.ends e).1 ∨ x' = (Upper.ends e).2 :=
    or_iff_not_imp_left.mpr fun a => by_contra fun g => D.noVertex e _ a g ⟨u,eq⟩
  cases b <;> rcases k with rfl|rfl
  · rfl
  · have t := D.simple e (eq.trans (D.finish e).symm)
    subst u
    exact ((start_lt_stop M e).not_ge ((unitInterval.le_one _).trans hu.2)).elim
  · have t := D.simple e (eq.trans (D.start e).symm)
    subst u
    exact ((start_lt_stop M e).not_ge (hu.1.trans (unitInterval.nonneg _))).elim
  rfl

lemma window_only (ch : Chords M) (ne : e ≠ f) (h : z ∈ window M e b)
    (k : z ∈ Set.range (D.arc f)) : z = D.pos (foot e b) := by
  by_cases a : z ∈ Set.range D.pos
  · obtain ⟨v,rfl⟩ := a
    exact congrArg D.pos (window_vertex ch h)
  rw [window_param ch] at h
  obtain ⟨u,hu,rfl⟩ := h
  have lab : D.asOrdinary.marked e u := .inr (.inr ⟨f,ne,k⟩)
  have mid := mark_inside M (e:=e) ⟨u,lab⟩ a
  cases b
  · exact (mid.1.not_ge hu.2).elim
  exact (mid.2.not_ge hu.1).elim

lemma windows_apart (ch : Chords M) (ne : foot e b ≠ foot f d) :
    Disjoint (window M e b) (window M f d) := by
  apply Set.disjoint_left.mpr
  intro z hz k
  by_cases ef : e = f
  · subst f
    rw [window_param ch] at hz k
    obtain ⟨u,hu,rfl⟩ := hz
    obtain ⟨v,hv,q⟩ := k
    have := D.simple e q
    subst v
    cases b <;> cases d
    · exact ne rfl
    · exact (start_lt_stop M e).not_ge (hv.1.trans hu.2)
    · exact (start_lt_stop M e).not_ge (hu.1.trans hv.2)
    exact ne rfl
  rw [window_only ch ef hz (window_subset ch _ _ k)] at k
  exact ne (window_vertex ch k)

lemma window_body (ch : Chords M) (h : z ∈ window M e b) (k : z ∈ body M f) :
    e = f ∧ z = anchor M e b := by
  have ef : e = f := by
    by_contra bad
    exact body_safe M k ⟨_,(window_only ch bad h (Set.image_subset_range _ _ k)).symm⟩
  subst f
  rw [window_param ch] at h
  refine ⟨rfl,?_⟩
  cases b
  · exact intervals_meet D.asOrdinary e h k
  exact intervals_meet D.asOrdinary e k h

#print axioms window_body
#print axioms windows_apart

def NearSet (F : ℝ → Set Point) (S : Set Point) : Prop :=
  IsClosed S ∧ ∀ O : Set Point, IsOpen O → S ⊆ O → ∀ᶠ ε in 𝓝[>] (0:ℝ), F ε ⊆ O

lemma NearSet.close {F G : ℝ → Set Point} {S T O : Set Point}
    (A : NearSet F S) (B : NearSet G T) (op : IsOpen O) (h : S ∩ T ⊆ O) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), F ε ∩ G ε ⊆ O := by
  have sub : S ⊆ Tᶜ ∪ O := by
    intro p hp
    by_cases t : p ∈ T
    · exact .inr (h ⟨hp,t⟩)
    exact .inl t
  obtain ⟨K,oK,sK,cK⟩ := normal_exists_closure_subset A.1 (B.1.isOpen_compl.union op) sub
  have Tsub : T ⊆ (closure K)ᶜ ∪ O := by
    intro p hp
    by_cases k : p ∈ closure K
    · exact .inr ((cK k).resolve_left (fun a => a hp))
    exact .inl k
  filter_upwards [A.2 K oK sK,B.2 _ (isClosed_closure.isOpen_compl.union op) Tsub] with ε f g q m
  exact (g m.2).resolve_left (fun n => n (subset_closure (f m.1)))

lemma NearSet.disj {F G : ℝ → Set Point} {S T : Set Point}
    (A : NearSet F S) (B : NearSet G T) (h : Disjoint S T) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Disjoint (F ε) (G ε) := by
  filter_upwards [A.close B isOpen_empty (Set.disjoint_iff_inter_eq_empty.mp h).subset] with ε z
  exact Set.disjoint_left.mpr fun _ a b => z ⟨a,b⟩

lemma near_core (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (i : Wire l m n t) :
    NearSet (fun ε => core A (delta A L ε) i) (body M (origin i)) :=
  ⟨closed_polygon (A _).bundle.original,fun O op sub =>
    (small A L i).eventually ((A _).bundle.small O op sub)⟩

lemma near_tip (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (i : Wire l m n t) (b : Bool) :
    Tendsto (fun ε => tip A L ε i b) (𝓝[>] 0) (𝓝 (anchor M (origin i) b)) := by
  have c : Continuous (shift (anchor M (origin i) b) (normal A (origin i) b)) := by unfold shift; fun_prop
  simpa only [tip,Function.comp_def,shift_zero] using (c.tendsto 0).comp (small A L i)

lemma foot_origin (i : Wire l m n t) (b : Bool) : foot (origin i) b = forget (foot i b) := by
  cases b <;> simp [foot,origin_ends]

lemma near_base (D : Drawing l m n) (i : Wire l m n t) (b : Bool) :
    Tendsto (fun ε => move D ε (foot i b)) (𝓝[>] 0) (𝓝 (D.pos (foot (origin i) b))) := by
  rw [foot_origin]
  exact near D _

lemma seg_compact (x y : Point) : IsCompact (Seg x y) := by
  unfold Seg; rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

lemma near_cap (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (i : Wire l m n t) (b : Bool) :
    NearSet (fun ε => cap A L ε i b) (window M (origin i) b) := by
  have c : IsCompact (window M (origin i) b) := seg_compact _ _
  refine ⟨c.isClosed,?_⟩
  intro O op sub
  obtain ⟨δ,hδ,inside⟩ := c.exists_thickening_subset_open op sub
  filter_upwards [(near_base D i b).eventually (Metric.ball_mem_nhds _ hδ),
    (near_tip A L i b).eventually (Metric.ball_mem_nhds _ hδ)] with ε h k z hz
  obtain ⟨w,hw,d⟩ := Harborth.Arc.nearSegment (Metric.mem_ball.mp h) (Metric.mem_ball.mp k) hz
  exact inside (Metric.mem_thickening_iff.mpr ⟨w,hw,d⟩)

#print axioms near_cap

def orient (b : Bool) (x u z : Point) :=
  if b then Band.side x u z else -Band.side x u z

lemma orient_shift (b : Bool) (x u : Point) (s : ℝ) : orient b x u (shift x u s) = 0 := by
  simp [orient]

lemma orient_seg {u : Point} {s : ℝ} (k : orient b x u y < 0)
    (h : z ∈ Seg y (shift x u s)) :
    z = shift x u s ∨ orient b x u z < 0 := by
  obtain ⟨i,_,hi,rfl⟩ := segment_line.mp h
  rcases hi.eq_or_lt with rfl|lt
  · left; simp [Upper.line]
  right
  have eq : orient b x u (Upper.line y (shift x u s) i) = (1-i) * orient b x u y := by
    cases b <;> simp [orient,Band.side,det,Upper.line,shift] <;> ring
  rw [eq]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr lt) k

lemma base_side (A : ∀ e, Lanes M e) (i : Wire l m n t) (b : Bool) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), orient b (anchor M (origin i) b) (normal A (origin i) b)
      (move D ε (foot i b)) < 0 := by
  have h : orient b (anchor M (origin i) b) (normal A (origin i) b)
      (D.pos (foot (origin i) b)) < 0 := by
    cases b
    · simp only [orient,Bool.false_eq_true,if_false,neg_lt_zero,foot]
      rw [← D.start]
      exact left_finish (A (origin i)).begin_left
    simp only [orient,if_true,foot]
    rw [← D.finish]
    exact (A (origin i)).end_left
  have c : Continuous (orient b (anchor M (origin i) b) (normal A (origin i) b)) := by
    unfold orient Band.side det; cases b <;> simp <;> fun_prop
  exact (near_base D i b).eventually ((isOpen_lt c continuous_const).eventually_mem h)

lemma core_side (A : ∀ e, Lanes M e) (e : Edge l m n) (b : Bool) :
    ∃ O ∈ 𝓝 (anchor M e b), ∀ᶠ s in 𝓝 (0:ℝ), ∀ z ∈ (A e).family s, z ∈ O →
      z = shift (anchor M e b) (normal A e b) s ∨
        0 < orient b (anchor M e b) (normal A e b) z := by
  cases b
  · obtain ⟨O,k,h⟩ := (A e).bundle.start
    exact ⟨O,k,h.mono fun s r z hz m => (r z hz m).imp_right fun g => neg_pos.mpr g⟩
  exact (A e).bundle.finish

lemma normal_ne (A : ∀ e, Lanes M e) (e : Edge l m n) (b : Bool) : normal A e b ≠ 0 := by
  cases b
  · exact left_ne (A e).begin_left
  exact left_ne (A e).end_left

lemma core_cap (ch : Chords M) (h : Guided D.asOrdinary L) (A : ∀ e, Lanes M e)
    (i j : Wire l m n t) (b : Bool) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ core A (delta A L ε) i, z ∈ cap A L ε j b →
      i = j ∧ z = tip A L ε j b := by
  by_cases eq : origin i = origin j
  · obtain ⟨O,k,hg⟩ := core_side A (origin j) b
    obtain ⟨V,s,o,m⟩ := mem_nhds_iff.mp k
    have inside : body M (origin i) ∩ window M (origin j) b ⊆ V := by
      intro z hz
      rw [(window_body ch hz.2 hz.1).2]
      exact m
    filter_upwards [positive,base_side A j b,(small A L i).eventually hg,
      (near_core A L i).close (near_cap A L j b) o inside] with ε he c g r z a d
    have meet := g z (by unfold core at a; rw [eq] at a; exact a) (s (r ⟨a,d⟩))
    have left := orient_seg c (s:=delta A L ε j) d
    have p := orient_shift b (anchor M (origin j) b) (normal A (origin j) b)
    have ze : z = tip A L ε j b := by
      rcases left with l|l
      · exact l
      rcases meet with e|e
      · rw [e,p] at l; exact (lt_irrefl _ l).elim
      exact (lt_asymm l e).elim
    refine ⟨?_,ze⟩
    rcases meet with e|e
    · exact by_contra fun bad => distinct ch h A he i j bad eq
        (shift_inj (normal_ne A (origin j) b) (e.symm.trans ze))
    rw [ze,tip,p] at e
    exact (lt_irrefl _ e).elim
  have dis := (near_core A L i).disj (near_cap A L j b)
    (Set.disjoint_left.mpr fun _ a d => eq (window_body ch d a).1.symm)
  filter_upwards [dis] with ε r z a d
  exact (Set.disjoint_left.mp r a d).elim

#print axioms core_cap


