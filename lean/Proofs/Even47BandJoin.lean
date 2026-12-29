import Even47BandLine

/-! Glue families at an arbitrary bend, retaining embeddedness, confinement
to any open neighborhood, and disjointness of distinct strands. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.Arc.Disks Filter Topology
noncomputable section
variable {x y z u v w : Point} {S T : Set Point} {F G : ℝ → Set Point}

lemma closed_polygon (p : Polygon x y S) : IsClosed S := by
  obtain ⟨a,_,rfl⟩ := p.path
  exact (isCompact_range a.continuous).isClosed

lemma polygon_ne (p : Polygon x y S) : x ≠ y := by
  obtain ⟨a,inj,_⟩ := p.path
  exact fun e => zero_ne_one (inj (a.source.trans (e.trans a.target.symm)))

namespace Bundle

lemma original (A : Bundle x y S u v F) : Polygon x y S := by
  simpa [A.zero] using A.poly.self_of_nhds

lemma avoid (A : Bundle x y S u v F) (h : z ∉ S) :
    ∃ W ∈ 𝓝 z, ∀ᶠ t in 𝓝 (0:ℝ), Disjoint W (F t) := by
  obtain ⟨U,o,i,c⟩ := normal_exists_closure_subset (closed_polygon A.original)
    (isClosed_singleton (x:=z)).isOpen_compl (Set.subset_compl_singleton_iff.mpr h)
  refine ⟨(closure U)ᶜ,isClosed_closure.isOpen_compl.mem_nhds (fun h => c h rfl),?_⟩
  filter_upwards [A.small U o i] with t ht
  exact Set.disjoint_left.mpr fun _ a b => a (subset_closure (ht b))

lemma common (A : Bundle x y S u v F) (B : Bundle y z T v w G)
    (only : ∀ p ∈ S, p ∈ T → p = y) :
    ∃ W ∈ 𝓝 (0:ℝ), ∀ s ∈ W, ∀ t ∈ W, ∀ p ∈ F s, p ∈ G t →
      p = shift y v s ∧ p = shift y v t := by
  obtain ⟨U,hU,f⟩ := A.finish
  obtain ⟨V,hV,g⟩ := B.start
  obtain ⟨J,sub,op,mem⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  have small : S ⊆ Tᶜ ∪ J := by
    intro p hp
    by_cases k : p ∈ T
    · exact .inr (by rwa [only p hp k])
    exact .inl k
  obtain ⟨K,oK,sK,cK⟩ := normal_exists_closure_subset (closed_polygon A.original)
    ((closed_polygon B.original).isOpen_compl.union op) small
  have Tsub : T ⊆ (closure K)ᶜ ∪ J := by
    intro p hp
    by_cases k : p ∈ closure K
    · exact .inr ((cK k).resolve_left (fun a => a hp))
    exact .inl k
  obtain ⟨W,hW,e⟩ : ∃ W ∈ 𝓝 (0:ℝ), ∀ t ∈ W,
      (∀ p ∈ F t, p ∈ U → p = shift y v t ∨ 0 < side y v p) ∧
      (∀ p ∈ G t, p ∈ V → p = shift y v t ∨ side y v p < 0) ∧
      F t ⊆ K ∧ G t ⊆ (closure K)ᶜ ∪ J :=
    ⟨_, f.and (g.and ((A.small K oK sK).and
      (B.small _ (isClosed_closure.isOpen_compl.union op) Tsub))),fun _ h => h⟩
  refine ⟨W,hW,?_⟩
  intro s hs t ht p a b
  have j := sub (((e t ht).2.2.2 b).resolve_left
    (fun h => h (subset_closure ((e s hs).2.2.1 a))))
  rcases (e s hs).1 p a j.1 with l|l <;> rcases (e t ht).2.1 p b j.2 with r|r
  · exact ⟨l,r⟩
  · rw [l,side_shift] at r; exact (lt_irrefl _ r).elim
  · rw [r,side_shift] at l; exact (lt_irrefl _ l).elim
  exact ((lt_asymm l r)).elim

theorem join (A : Bundle x y S u v F) (B : Bundle y z T v w G) (nv : v ≠ 0)
    (only : ∀ p ∈ S, p ∈ T → p = y) :
    Bundle x z (S ∪ T) u w (fun t => F t ∪ G t) := by
  obtain ⟨W,hW,common⟩ := A.common B only
  refine ⟨by rw [A.zero,B.zero],?_,?_,?_,?_,?_⟩
  · filter_upwards [hW,A.poly,B.poly] with t ht a b
    exact a.join b fun p m h => (common t ht t ht p m h).1
  · intro O op sub
    filter_upwards [A.small O op (Set.union_subset_iff.mp sub).1,
      B.small O op (Set.union_subset_iff.mp sub).2] with t a b
    exact Set.union_subset a b
  · obtain ⟨U,hU,h⟩ := A.start
    obtain ⟨V,hV,k⟩ := B.avoid (z:=x)
      (fun h => polygon_ne A.original (only x A.original.ends.1 h))
    refine ⟨U ∩ V,inter_mem hU hV,?_⟩
    filter_upwards [h,k] with t a b p hp m
    exact a p (hp.resolve_right (fun q => Set.disjoint_left.mp b m.2 q)) m.1
  · obtain ⟨U,hU,h⟩ := B.finish
    obtain ⟨V,hV,k⟩ := A.avoid (z:=z)
      (fun h => polygon_ne B.original (only z h B.original.ends.2).symm)
    refine ⟨U ∩ V,inter_mem hU hV,?_⟩
    filter_upwards [h,k] with t a b p hp m
    exact a p (hp.resolve_left (fun q => Set.disjoint_left.mp b m.2 q)) m.1
  · have wh : W ×ˢ W ∈ 𝓝 ((0:ℝ),(0:ℝ)) := prod_mem_nhds hW hW
    filter_upwards [wh,A.separate,B.separate] with p hp a b lt
    apply Set.disjoint_left.mpr
    rintro j (f|g) (h|k)
    · exact Set.disjoint_left.mp (a lt) f h
    · obtain ⟨e,r⟩ := common _ hp.1 _ hp.2 j f k
      exact lt.ne (shift_inj nv (e.symm.trans r))
    · obtain ⟨e,r⟩ := common _ hp.2 _ hp.1 j h g
      exact lt.ne (shift_inj nv (r.symm.trans e))
    exact Set.disjoint_left.mp (b lt) g k

#print axioms join
end Bundle
end
end Harborth.Even47.Band
