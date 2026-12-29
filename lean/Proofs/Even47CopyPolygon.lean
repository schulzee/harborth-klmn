import Even47CopyRoutes

/-! A new simple arc contained locally in an old simple arc has the same
germ at any interior point of the new arc. Applications below preserve
each transverse crossing during polygonal approximation. -/
namespace Harborth.Even47.Copy
open Harborth.Upper Harborth.TripArc Harborth.Arc.Disks Filter Topology
noncomputable section

theorem interior_germ {f g : unitInterval → Point} {u : unitInterval}
    (cf : Continuous f) (cg : Continuous g) (fi : Function.Injective f)
    (gi : Function.Injective g) (hu : u ∈ Set.Ioo 0 1)
    (near : ∀ᶠ x in 𝓝 (g u), x ∈ Set.range g → x ∈ Set.range f) :
    ∀ᶠ x in 𝓝 (g u), x ∈ Set.range g ↔ x ∈ Set.range f := by
  have H : {t | g t ∈ Set.range f} ∈ 𝓝 u :=
    (cg.continuousAt.tendsto.eventually near).mono fun t h => h ⟨t,rfl⟩
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨_,hu.1⟩ ⟨_,hu.2⟩).mp H
  obtain ⟨i,ai,iu⟩ := exists_between ha
  obtain ⟨j,uj,jb⟩ := exists_between hb
  let F := Function.invFun f ∘ g
  have e (t) (ht : t ∈ Set.Icc i j) : f (F t) = g t :=
    Function.invFun_eq (show ∃ v, f v = g t from sub ⟨ai.trans_le ht.1,ht.2.trans_lt jb⟩)
  have cont : ContinuousOn F (Set.Icc i j) := by
    rw [(cf.isClosedEmbedding fi).isInducing.continuousOn_iff]
    exact cg.continuousOn.congr e
  have inj : Set.InjOn F (Set.Icc i j) := by
    intro s hs t ht eq
    exact gi ((e s hs).symm.trans ((congrArg f eq).trans (e t ht)))
  have mid : u ∈ Set.Icc i j := ⟨iu.le,uj.le⟩
  have le := (iu.trans uj).le
  have h : F '' Set.Icc i j ∈ 𝓝 (F u) := by
    rcases cont.strictMonoOn_of_injOn_Icc' le inj with mono|anti
    · exact Filter.mem_of_superset (Icc_mem_nhds (mono (Set.left_mem_Icc.mpr le) mid iu)
        (mono mid (Set.right_mem_Icc.mpr le) uj)) (intermediate_value_Icc le cont)
    exact Filter.mem_of_superset (Icc_mem_nhds (anti mid (Set.right_mem_Icc.mpr le) uj)
      (anti (Set.left_mem_Icc.mpr le) mid iu)) (intermediate_value_Icc' le cont)
  obtain ⟨U,subU,op,mem⟩ := mem_nhds_iff.mp h
  have off : g u ∉ f '' Uᶜ := by
    rintro ⟨t,ht,eq⟩
    exact ht ((fi (eq.trans (e u mid).symm)).symm ▸ mem)
  filter_upwards [near, (op.isClosed_compl.isCompact.image cf).isClosed.isOpen_compl.mem_nhds off]
    with x hx free
  refine ⟨hx,?_⟩
  rintro ⟨t,rfl⟩
  have ht : t ∈ U := by by_contra z; exact free ⟨t,z,rfl⟩
  obtain ⟨s,hs,rfl⟩ := subU ht
  exact ⟨s,(e s hs).symm⟩

#print axioms interior_germ


open Harborth.TripArc.Ordinary
variable {l m n : ℕ} {D : Ordinary l m n}

/- Adapted from Published567BandPolygons, Published567Assembly and
Published567Polygonize. Keep the closure of the replacement region off
all marks and retain the edge-image equations at assembly. -/
theorem protected_polygons
    (localLines : ∀ e (i : D.Label e), ∃ V : Set Point, IsOpen V ∧ D.arc e i.val ∈ V ∧
      ∃ a b : Point, ∀ x ∈ V, x ∈ Set.range (D.arc e) → x ∈ segment ℝ a b) :
    ∃ V : Set Point, closure V ⊆ (D.markSet ∪ Set.range D.pos)ᶜ ∧ ∃ F : D.Band → Set Point,
      (∀ p, Polygon (D.first p) (D.last p) (F p) ∧
        F p ⊆ D.span p ∪ V) ∧
      ∀ p q, p ≠ q → F p ∩ F q ⊆ D.span p ∩ D.span q := by
  classical
  choose U op loc lines using localLines
  obtain ⟨M⟩ := windows (D := D) (U := U) op loc
  have arcs (p : D.Band) : ∃ γ : _root_.Path (entry M p) (exit M p), Set.range γ = middle M p := by
    obtain ⟨γ,_,im⟩ := (M p.1).arc (D.cont _) (D.simple _) p.2
    exact ⟨γ,im⟩
  choose γ im using arcs
  have old := protected_exits M lines
  have op' : IsOpen (D.markSet ∪ Set.range D.pos)ᶜ :=
    ((Set.finite_range _).isClosed.union (Set.finite_range _).isClosed).isOpen_compl
  have cl : IsClosed (⋃ p, Set.range (γ p)) :=
    isClosed_iUnion_of_finite (fun p => (isCompact_range (γ p).continuous).isClosed)
  obtain ⟨V,ov,inV,cv⟩ := normal_exists_closure_subset cl op'
    (Set.iUnion_subset fun p => by rw [im]; exact middle_safe M p)
  have out : V ⊆ (D.markSet ∪ Set.range D.pos)ᶜ := subset_closure.trans cv
  obtain ⟨F,poly,inter⟩ := bridge_family D.first D.last (entry M) (exit M) γ
    (fun _ => V) (fun _ => ov)
    (fun p => (Set.subset_iUnion (fun q => Set.range (γ q)) p).trans inV)
    (fun p h => out h (.inl ⟨⟨p.1,p.2.val.1⟩,rfl⟩)) (fun p h => out h (.inl ⟨⟨p.1,p.2.val.2⟩,rfl⟩))
    (fun p => (old p).1)
    (fun p q ne => by simpa only [im] using (show Disjoint (middle M p) (middle M q) from middle_disjoint M ne))
    (fun p q ne => by rw [im]; exact (middle_clear M p q ne).mono_right (old q).2)
  exact ⟨V,cv,F,fun p => ⟨(poly p).1,(poly p).2.trans
      (Set.union_subset_union (old p).2 (Set.Subset.refl _))⟩,
    fun p q ne => (inter p q ne).trans (Set.inter_subset_inter (old p).2 (old q).2)⟩

theorem assemble_images (F : D.Band → Set Point)
    (inside : ∀ p, F p ⊆ D.span p ∪ (D.markSet ∪ Set.range D.pos)ᶜ)
    (sep : ∀ p q, p ≠ q → F p ∩ F q ⊆ D.span p ∩ D.span q)
    (poly : ∀ e, Polygon (D.pos (Upper.ends e).1) (D.pos (Upper.ends e).2) (D.pieces F e))
    (keep : ∀ e (i : D.Label e), D.arc e i.val ∈ D.pieces F e) :
    ∃ E : Ordinary l m n, E.Polygonal ∧ E.pos = D.pos ∧ E.cost = D.cost ∧
      (∀ i, Set.range (E.arc i) = D.pieces F i) ∧
      ∀ e d, e ≠ d → E.meetings e d = D.meetings e d := by
  have marks (e d) (ne : e ≠ d) (z) (he : z ∈ Set.range (D.arc e))
      (hd : z ∈ Set.range (D.arc d)) : z ∈ D.pieces F e := by
    obtain ⟨t,rfl⟩ := he
    exact keep e ⟨t,.inr (.inr ⟨d,ne,hd⟩)⟩
  have avoid (e v) (h : D.pos v ∈ D.pieces F e) : D.pos v ∈ Set.range (D.arc e) := by
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
    exact Set.image_subset_range _ _
      ((inside ⟨e,p⟩ hp).resolve_right (fun off => off (.inr ⟨v,rfl⟩)))
  have eq (e d) (ne : e ≠ d) (z : Point) :
      (z ∈ D.pieces F e ∧ z ∈ D.pieces F d) ↔
      z ∈ Set.range (D.arc e) ∧ z ∈ Set.range (D.arc d) := by
    constructor
    · rintro ⟨he,hd⟩
      obtain ⟨p,hp⟩ := Set.mem_iUnion.mp he
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hd
      have hit := sep ⟨e,p⟩ ⟨d,q⟩ (fun h => ne (congrArg Sigma.fst h)) ⟨hp,hq⟩
      exact ⟨Set.image_subset_range _ _ hit.1,Set.image_subset_range _ _ hit.2⟩
    · exact fun h => ⟨marks e d ne z h.1 h.2,marks d e ne.symm z h.2 h.1⟩
  obtain ⟨E,pos,img,h,cost⟩ := D.assemble (D.pieces F) (Equiv.refl _)
    (fun e => (poly e).path) (fun _ => rfl) avoid eq
  refine ⟨E,?_,pos,cost,img,?_⟩
  · intro e
    rw [pos,img]
    exact poly e
  · intro e d ne
    simpa using h e d ne

theorem polygonize_near (lines : D.LocalLines) :
    ∃ V : Set Point, closure V ⊆ (D.markSet ∪ Set.range D.pos)ᶜ ∧ ∃ E : Ordinary l m n, E.Polygonal ∧ E.pos = D.pos ∧ E.cost = D.cost ∧
      (∀ i, Set.range (E.arc i) ⊆ Set.range (D.arc i) ∪ V) ∧
      ∀ e d, e ≠ d → E.meetings e d = D.meetings e d := by
  obtain ⟨V,cv,F,prop,sep⟩ := protected_polygons (D:=D) lines
  let a (e) : D.Label e := ⟨0,.inl rfl⟩
  let b (e) : D.Label e := ⟨1,.inr (.inl rfl)⟩
  have inside (p) := (prop p).2.trans
    (Set.union_subset_union (Set.Subset.refl _) (subset_closure.trans cv))
  suffices polys : (∀ e, Polygon (D.pos (Upper.ends e).1) (D.pos (Upper.ends e).2) (D.pieces F e)) ∧
      (∀ e (i : D.Label e), D.arc e i.val ∈ D.pieces F e) by
    obtain ⟨E,poly,pos,cost,img,h⟩ := assemble_images F inside sep polys.1 polys.2
    refine ⟨V,cv,E,poly,pos,cost,?_,h⟩
    intro i
    rw [img]
    apply Set.iUnion_subset
    intro p
    exact (prop ⟨i,p⟩).2.trans
      (Set.union_subset_union (Set.image_subset_range _ _) (Set.Subset.refl _))
  constructor
  · intro e
    rw [← D.start e,← D.finish e]
    exact join_gaps (t:=D.time e) (a:=a e) (b:=b e) (D.simple e) Subtype.val_injective
      (fun p => F ⟨e,p⟩) (fun p => (prop ⟨e,p⟩).1)
      (fun p q ne => sep ⟨e,p⟩ ⟨e,q⟩ (fun h => ne (by simpa using h))) rfl rfl
  · intro e i
    obtain ⟨p,hp⟩ := gap_endpoint (t:=D.time e) (a:=a e) (b:=b e) zero_lt_one i
    apply Set.mem_iUnion.mpr
    refine ⟨p,?_⟩
    rcases hp with h|h
    · rw [← h]; exact (prop ⟨e,p⟩).1.ends.1
    · rw [← h]; exact (prop ⟨e,p⟩).1.ends.2


#print axioms polygonize_near

theorem local_lines_straight (st : D.StraightMeetings) :
    ∃ E : Ordinary l m n, E.LocalLines ∧ E.StraightMeetings ∧
      ∀ e d, e ≠ d → E.meetings e d = D.meetings e d := by
  obtain ⟨r,t,p,_,E,pos,img,_,same⟩ := D.vertex_local (fun _ => 1) (fun _ => zero_lt_one)
  have germ : ∀ v, ∀ᶠ x in 𝓝 (D.pos v), ∀ e, x ∈ Set.range (E.arc e) ↔ x ∈ D.updated t e :=
    fun _ => Eventually.of_forall fun _ e => by rw [img]
  have straight : E.StraightMeetings := by
    intro e d ne z h
    rw [(same e d ne).1] at h
    exact ((same e d ne).2 z h).straight (st e d ne z h)
  refine ⟨E,?_,straight,fun e d ne => (same e d ne).1⟩
  intro e i
  by_cases ep : i.val = 0 ∨ i.val = 1
  · exact vertex_lines p pos germ e i.val ep
  obtain ⟨d,ne,hit⟩ := (i.property.resolve_left (fun h => ep (.inl h))).resolve_left
    (fun h => ep (.inr h))
  have nv : E.arc e i.val ∉ Set.range E.pos := by
    rintro ⟨v,hv⟩
    by_cases a : v = (Upper.ends e).1
    · subst v
      exact ep (.inl (E.simple e (hv.symm.trans (E.start e).symm)))
    by_cases b : v = (Upper.ends e).2
    · subst v
      exact ep (.inr (E.simple e (hv.symm.trans (E.finish e).symm)))
    exact E.noVertex e v a b ⟨i.val,hv.symm⟩
  obtain ⟨a,b,_,_,_,near⟩ := straight e d ne _ ⟨⟨⟨i.val,rfl⟩,hit⟩,nv⟩
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp near
  exact ⟨V,op,mem,a,b,fun _ hx => (sub hx).1.mp⟩

theorem polygonal_straight (st : D.StraightMeetings) :
    ∃ E : Ordinary l m n, E.Polygonal ∧ E.StraightMeetings ∧
      ∀ e d, e ≠ d → E.meetings e d = D.meetings e d := by
  obtain ⟨F,lines,straight,m⟩ := local_lines_straight st
  obtain ⟨V,cv,E,poly,_,_,img,meet⟩ := polygonize_near lines
  refine ⟨E,poly,?_,fun e d ne => (meet e d ne).trans (m e d ne)⟩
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

#print axioms polygonal_straight


open Harborth.TripArc.Cut Harborth.Even47.Parity

lemma hits_iff (A : Drawing l m n) (e d : Upper.Edge l m n) :
    hits A e d ↔ Separate e d ∧ (A.asOrdinary.meetings e d).Nonempty := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨z,a,b⟩ := Set.not_disjoint_iff.mp h
    exact ⟨s,z,A.asOrdinary.separate_meeting s a b⟩
  rintro ⟨s,z,h⟩
  exact ⟨s,Set.not_disjoint_iff.mpr ⟨z,h.1⟩⟩

theorem polygonal_drawing (A : Drawing l m n) (st : A.asOrdinary.StraightMeetings) :
    ∃ B : Drawing l m n, B.asOrdinary.Polygonal ∧ B.asOrdinary.StraightMeetings ∧
      ∀ e d, score B e d = score A e d := by
  obtain ⟨E,p,s,meet⟩ := polygonal_straight st
  have red : E.Reduced := by
    constructor
    · intro e d ne inc
      rw [meet e d ne]
      exact A.ordinary_reduced.clean e d ne inc
    intro e d sep
    have ne : e ≠ d := by rintro rfl; exact sep.1 rfl
    rw [meet e d ne]
    exact A.ordinary_reduced.once e d sep
  refine ⟨E.toDrawing red,p,s,?_⟩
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

/-- Remaining geometric construction. It suffices to work with straight
crossings on polygonal drawings, and to realize edge pairs individually. -/
def PolygonalRouting : Prop := ∀ l m n t : ℕ, 0 < l → 0 < m → 0 < n → 0 < t →
  ∀ A : Drawing l m n, A.asOrdinary.Polygonal → A.asOrdinary.StraightMeetings →
    ∃ (o : Fin n → Order l m), ∀ (L : Fin n → Layout l m), (∀ v, (L v).o = o v) →
      ∃ E : Drawing (t*n) l m, E.asOrdinary.StraightMeetings ∧ Routes A E L

theorem routing_of_polygonal (r : PolygonalRouting) : Routing := by
  intro l m n t a b c ht A st
  obtain ⟨B,p,s,h⟩ := polygonal_drawing A st
  obtain ⟨o,g⟩ := r l m n t a b c ht B p s
  refine ⟨o,?_⟩
  intro L hl
  obtain ⟨E,u,v⟩ := g L hl
  refine ⟨E,u,?_,?_,?_⟩
  · intro i j
    rw [v.fixed,h]
  · intro i q k z
    rw [v.single,h]
  intro x y i j z w
  rw [v.stars,h]

theorem localCopy_of_polygonal (r : PolygonalRouting) : LocalCopy Realized :=
  localCopy_of_routing (routing_of_polygonal r)

#print axioms polygonal_drawing
#print axioms localCopy_of_polygonal
end
end Harborth.Even47.Copy
