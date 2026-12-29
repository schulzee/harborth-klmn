import Even47BandPolygon

/-! The pieces between the vertex and crossing windows of an actual
polygonal drawing are simple polygonal arcs. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.Arc.Disks Harborth.TripArc Harborth.TripArc.Ordinary Filter Topology
noncomputable section

theorem path_image {f : unitInterval → Point} (cf : Continuous f) (fi : Function.Injective f)
    {a b : unitInterval} (ab : a < b) {S : Set Point}
    (h : Polygon (f a) (f b) S) (sub : S ⊆ Set.range f) :
    S = f '' Set.Icc a b := by
  obtain ⟨g,gi,rfl⟩ := h.path
  let F := Function.invFun f ∘ g
  have e (t) : f (F t) = g t := Function.invFun_eq (show ∃ v, f v = g t from sub ⟨t,rfl⟩)
  have cont : Continuous F := by
    rw [(cf.isClosedEmbedding fi).isInducing.continuous_iff]
    exact g.continuous.congr (fun t => (e t).symm)
  have inj : Function.Injective F := fun _ _ h => gi
    ((e _).symm.trans ((congrArg f h).trans (e _)))
  have z : F 0 = a := fi ((e _).trans g.source)
  have o : F 1 = b := fi ((e _).trans g.target)
  have mono := cont.continuousOn.strictMonoOn_of_injOn_Icc (a:=0) (b:=1) zero_le_one
    (by rw [z,o]; exact ab.le) inj.injOn
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    have ht : 0 ≤ t := unitInterval.nonneg t
    have t1 : t ≤ 1 := unitInterval.le_one t
    refine ⟨F t,⟨?_,?_⟩,e t⟩
    · rw [← z]; exact mono.monotoneOn (Set.left_mem_Icc.mpr zero_le_one) ⟨ht,t1⟩ ht
    rw [← o]; exact mono.monotoneOn ⟨ht,t1⟩ (Set.right_mem_Icc.mpr zero_le_one) t1
  rintro ⟨s,hs,rfl⟩
  obtain ⟨t,_,rfl⟩ := intermediate_value_Icc (show (0:unitInterval) ≤ 1 from zero_le_one)
    cont.continuousOn (show s ∈ Set.Icc (F 0) (F 1) by rwa [z,o])
  exact ⟨t,(e t).symm⟩

theorem subpolygon {f : unitInterval → Point} (cf : Continuous f) (fi : Function.Injective f)
    (h : Polygon (f 0) (f 1) (Set.range f)) {a b : unitInterval} (ab : a < b) :
    Polygon (f a) (f b) (f '' Set.Icc a b) := by
  obtain ⟨S,s,p⟩ := h.cut (Set.mem_range_self b) (fi.ne ((show 0 ≤ a from unitInterval.nonneg a).trans_lt ab).ne)
  have eq := path_image cf fi ((show 0 ≤ a from unitInterval.nonneg a).trans_lt ab) p s
  obtain ⟨T,t,q⟩ := p.reverse.cut (z:=f a) (by rw [eq]; exact ⟨a,⟨unitInterval.nonneg _,ab.le⟩,rfl⟩)
    (fi.ne ab.ne')
  rw [← path_image cf fi ab q.reverse (t.trans s)]
  exact q.reverse

variable {l m n : ℕ} {D : Ordinary l m n} {U : D.Sites}

theorem middle_polygon (poly : D.Polygonal) (M : D.Windows U) (p : D.Band) :
    Polygon (entry M p) (exit M p) (middle M p) := by
  apply subpolygon (D.cont _) (D.simple _) _ ((M p.1).gap _ _ p.2.property.1)
  rw [D.start,D.finish]
  exact poly _

#print axioms middle_polygon


/-- Corridors have disjoint closures. They miss marks, vertices and all
the original spans of other bands, including the ends inside windows. -/
structure Corridors (M : D.Windows U) (V : D.Band → Set Point) : Prop where
  op : ∀ p, IsOpen (V p)
  inside : ∀ p, middle M p ⊆ V p
  safe : ∀ p, closure (V p) ⊆ (D.markSet ∪ Set.range D.pos)ᶜ
  other : ∀ p q, p ≠ q → Disjoint (closure (V p)) (D.span q)
  apart : Pairwise fun p q => Disjoint (closure (V p)) (closure (V q))

theorem separated (M : D.Windows U) : ∃ V, Corridors M V := by
  let K := fun p : D.Band => ⋃ q : {q : D.Band // p ≠ q}, D.span q.val
  have cl (p) : IsClosed (K p) := by
    apply isClosed_iUnion_of_finite
    intro q
    exact (isClosed_Icc.isCompact.image (D.cont _)).isClosed
  have clear (p) : Disjoint (middle M p) (K p) := by
    apply Set.disjoint_left.mpr
    intro z hz hk
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hk
    exact Set.disjoint_left.mp (middle_clear M _ _ q.property) hz hq
  have op : IsOpen (D.markSet ∪ Set.range D.pos)ᶜ :=
    ((Set.finite_range _).isClosed.union (Set.finite_range _).isClosed).isOpen_compl
  obtain ⟨V,h,d⟩ := corridors (S:=middle M)
    (fun p => (M p.1).compact (D.cont _) p.2) (middle_disjoint M)
    (fun _ => op) (middle_safe M) cl clear
  refine ⟨V,fun p => (h p).1,fun p => (h p).2.1,fun p => (h p).2.2.1,?_,d⟩
  intro p q ne
  exact (h p).2.2.2.mono_right (Set.subset_iUnion (fun i : {i : D.Band // p ≠ i} =>
    D.span i.val) ⟨q,ne⟩)

def strand {I : Type} (F : I → ℝ → Set Point) (N : I → ℕ) (r : ℝ)
    (i : Σ p, Fin (N p)) := F i.1 (offsets (N i.1) r i.2)

theorem simultaneous {M : D.Windows U} {V : D.Band → Set Point} (C : Corridors M V)
    {u v : D.Band → Point} {F : D.Band → ℝ → Set Point}
    (bundles : ∀ p, Bundle (entry M p) (exit M p) (middle M p) (u p) (v p) (F p))
    (N : D.Band → ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ i : Σ p, Fin (N p), strand F N r i ⊆ V i.1 ∧
        Polygon (shift (entry M i.1) (u i.1) (offsets (N i.1) r i.2))
          (shift (exit M i.1) (v i.1) (offsets (N i.1) r i.2)) (strand F N r i)) ∧
      Pairwise (fun i j => Disjoint (strand F N r i) (strand F N r j)) := by
  filter_upwards [eventually_all.mpr (fun p =>
    partition (bundles p) (C.op p) (C.inside p) (N p))] with r hr
  refine ⟨fun i => ((hr i.1).1 i.2).symm,?_⟩
  rintro ⟨p,i⟩ ⟨q,j⟩ ne
  by_cases e : p = q
  · subst q
    exact (hr p).2 (show i ≠ j by rintro rfl; exact ne rfl)
  exact (C.apart e).mono (((hr p).1 i).2.trans subset_closure) (((hr q).1 j).2.trans subset_closure)

theorem middle_bundles (poly : D.Polygonal) (M : D.Windows U) :
    ∃ (u v : D.Band → Point) (F : D.Band → ℝ → Set Point), ∀ p, Bundle (entry M p) (exit M p) (middle M p) (u p) (v p) (F p) := by
  choose u v F b using fun p => exists_bundle (middle_polygon poly M p)
  exact ⟨u,v,F,b⟩

#print axioms separated
#print axioms simultaneous
#print axioms middle_bundles
end
end Harborth.Even47.Band
