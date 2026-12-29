import ArcDefs

/-! An affine realization of a generic straight-line placement as a drawing
    by continuous injective arcs, with exactly the same crossing count. -/
namespace Harborth.Arc
open Harborth.Two Harborth.Two.GridModel Harborth.Two.Support Harborth.Upper
open scoped Classical
noncomputable section
variable {m n : ℕ} {f : Place 2 m n} {e d g : E m n}

def affineArc (f : Place 2 m n) (e : E m n) (t : unitInterval) :=
  Upper.line (f (src e)) (f (dst e)) t

@[simp] lemma affine_start (f : Place 2 m n) (e : E m n) :
    affineArc f e 0 = f (src e) := by simp [affineArc, Upper.line]

@[simp] lemma affine_finish (f : Place 2 m n) (e : E m n) :
    affineArc f e 1 = f (dst e) := by simp [affineArc, Upper.line]

lemma affine_simple (hx : Function.Injective fun i => (f i).1)
    (he : realEdge e) : Function.Injective (affineArc f e) := by
  intro a b eq
  apply Subtype.ext
  have h := congrArg Prod.fst eq
  simp only [affineArc, Upper.line] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ((a : ℝ)-b) * ((f (src e)).1 - (f (dst e)).1) = 0
    by linear_combination -h)).resolve_right
  exact sub_ne_zero.mpr (span_ne hx he)

lemma affine_avoid (hf : Valid f) (he : realEdge e) {v : V 2 m n}
    (a : v ≠ src e) (b : v ≠ dst e) : f v ∉ Set.range (affineArc f e) := by
  rintro ⟨t,h⟩
  apply hf.2 _ _ _ (GridModel.edge_color he) a b
  rw [← h]
  exact det_self _ _ _

private lemma end_or {v : V 2 m n} (hf : Valid f) (hd : realEdge d)
    (z : det (f (src d)) (f (dst d)) (f v) = 0) : v = src d ∨ v = dst d := by
  by_contra! h
  exact hf.2 _ _ _ (GridModel.edge_color hd) h.1 h.2 z

lemma affine_once (hf : Valid f) (he : realEdge e) (hd : realEdge d) (ne : e ≠ d) :
    (Set.range (affineArc f e) ∩ Set.range (affineArc f d)).Subsingleton := by
  have atD (t : unitInterval) (h : affineArc f e t ∈ Set.range (affineArc f d)) :
      (1-(t : ℝ)) * det (f (src d)) (f (dst d)) (f (src e)) +
        t * det (f (src d)) (f (dst d)) (f (dst e)) = 0 := by
    obtain ⟨u,hu⟩ := h
    rw [← det_line, ← show affineArc f d u = Upper.line _ _ t from hu]
    exact det_self _ _ _
  rintro _ ⟨⟨t,rfl⟩,ht⟩ _ ⟨⟨u,rfl⟩,hu⟩
  by_cases same : t = u
  · rw [same]
  have tu : (t : ℝ) - u ≠ 0 := sub_ne_zero.mpr (fun h => same (Subtype.ext h))
  have h₁ : det (f (src d)) (f (dst d)) (f (src e)) = 0 := by
    apply (mul_eq_zero.mp (show ((t : ℝ)-u) * _ = 0 from ?_)).resolve_left tu
    linear_combination (t : ℝ) * atD u hu - (u : ℝ) * atD t ht
  have h₂ : det (f (src d)) (f (dst d)) (f (dst e)) = 0 := by
    apply (mul_eq_zero.mp (show ((t : ℝ)-u) * _ = 0 from ?_)).resolve_left tu
    linear_combination (1-(u : ℝ)) * atD t ht - (1-(t : ℝ)) * atD u hu
  exfalso
  have diff : src e ≠ dst e := fun h => GridModel.edge_color he (congrArg color h)
  rcases end_or hf hd h₁ with a|a <;> rcases end_or hf hd h₂ with b|b
  · exact diff (a.trans b.symm)
  · exact ne (Prod.ext (source_inj a) (target_inj b))
  · have u := meet_vertex e.1 d.2 a
    have v := meet_vertex d.1 e.2 b.symm
    exact he ⟨by tauto, by tauto⟩
  · exact diff (a.trans b.symm)

lemma affine_incident (hf : Valid f) (he : realEdge e) (hd : realEdge d)
    (ne : e ≠ d) (h : ¬ free e d) (z : Point)
    (hz : z ∈ Set.range (affineArc f e)) (hdz : z ∈ Set.range (affineArc f d)) :
    z = f (src e) ∨ z = f (dst e) := by
  have unique := affine_once hf he hd ne
  rcases Polygonal.adjacent he hd h with a|a|a|a
  · exact .inl (unique ⟨hz,hdz⟩ ⟨⟨0,affine_start _ _⟩,⟨0,by rw [affine_start,a]⟩⟩)
  · exact .inr (unique ⟨hz,hdz⟩ ⟨⟨1,affine_finish _ _⟩,⟨1,by rw [affine_finish,a]⟩⟩)
  · exact .inl (unique ⟨hz,hdz⟩ ⟨⟨0,affine_start _ _⟩,⟨1,by rw [affine_finish,a]⟩⟩)
  · exact .inr (unique ⟨hz,hdz⟩ ⟨⟨1,affine_finish _ _⟩,⟨0,by rw [affine_start,a]⟩⟩)

private lemma diff_ends (he : realEdge e) : src e ≠ dst e :=
  fun h => GridModel.edge_color he (congrArg color h)

lemma affine_no_triple (hg : General f) (a : free e d) (b : free d g) (c : free e g)
    (z : Point) (hz : z ∈ Set.range (affineArc f e)) (hdz : z ∈ Set.range (affineArc f d)) :
    z ∉ Set.range (affineArc f g) := by
  obtain ⟨t,ht⟩ := hz
  obtain ⟨u,hu⟩ := hdz
  rintro ⟨v,hv⟩
  let ix : Fin 6 → V 2 m n := ![src e,dst e,src d,dst d,src g,dst g]
  have inj : Function.Injective ix := by
    have e' := diff_ends a.2.2.1
    have d' := diff_ends b.2.2.1
    have g' := diff_ends c.2.2.2.1
    obtain ⟨a₁,a₂,a₃,a₄⟩ := free_endpoints a
    obtain ⟨b₁,b₂,b₃,b₄⟩ := free_endpoints b
    obtain ⟨c₁,c₂,c₃,c₄⟩ := free_endpoints c
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ix, e',d',g',e'.symm,d'.symm,g'.symm,
        a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,c₃,c₄,
        a₁.symm,a₂.symm,a₃.symm,a₄.symm,b₁.symm,b₂.symm,b₃.symm,b₄.symm,
        c₁.symm,c₂.symm,c₃.symm,c₄.symm]
  exact no_three hg ⟨ix,inj⟩ t u v (ht.trans hv.symm) (hu.trans hv.symm)

def affineDrawing (hf : Valid f) (hg : General f)
    (hx : Function.Injective fun i => (f i).1) : Drawing m n where
  pos := f
  inj := hf.1
  arc := affineArc f
  cont := by intro e; unfold affineArc Upper.line; fun_prop
  simple := fun _ he => affine_simple hx he
  start := affine_start f
  finish := affine_finish f
  noVertex := fun _ he _ a b => affine_avoid hf he a b
  incident := fun _ _ he hd ne h => affine_incident hf he hd ne h
  once := fun _ _ h => affine_once hf h.2.2.1 h.2.2.2.1 (fun t => h.1 (congrArg Prod.fst t))
  noTriple := fun _ _ _ a b c => affine_no_triple hg a b c

private lemma interior_at (hf : Valid f) (hd : realEdge d)
    (a : src e ≠ src d) (b : src e ≠ dst d) (c : dst e ≠ src d) (k : dst e ≠ dst d)
    {t : unitInterval} (h : affineArc f e t ∈ Set.range (affineArc f d)) :
    0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  refine ⟨lt_of_le_of_ne t.property.1 ?_,lt_of_le_of_ne t.property.2 ?_⟩
  · intro h₀
    rw [show t = 0 from Subtype.ext h₀.symm,affine_start] at h
    exact affine_avoid hf hd a b h
  · intro h₁
    rw [show t = 1 from Subtype.ext h₁,affine_finish] at h
    exact affine_avoid hf hd c k h

lemma affine_cross (hf : Valid f) (h : free e d) :
    ¬ Disjoint (Set.range (affineArc f e)) (Set.range (affineArc f d)) ↔
      Cross (f (src e)) (f (dst e)) (f (src d)) (f (dst d)) := by
  obtain ⟨a,b,c,k⟩ := free_endpoints h
  rw [← meet_iff (hf.2 _ _ _ (GridModel.edge_color h.2.2.2.1) a b)
    (hf.2 _ _ _ (GridModel.edge_color h.2.2.1) a.symm c.symm),Set.not_disjoint_iff]
  constructor
  · rintro ⟨z,⟨t,ht⟩,⟨u,hu⟩⟩
    have eq := ht.trans hu.symm
    have i := interior_at hf h.2.2.2.1 a b c k (t := t) ⟨u,eq.symm⟩
    have j := interior_at hf h.2.2.1 a.symm c.symm b.symm k.symm (t := u) ⟨t,eq⟩
    exact ⟨t,u,i.1,i.2,j.1,j.2,eq⟩
  · rintro ⟨t,u,i,j,r,s,eq⟩
    exact ⟨_,⟨⟨t,i.le,j.le⟩,rfl⟩,⟨⟨u,r.le,s.le⟩,eq.symm⟩⟩

theorem affine_count (hf : Valid f) (hg : General f)
    (hx : Function.Injective fun i => (f i).1) :
    count (affineDrawing hf hg hx) = Upper.count f := by
  have eq := GridModel.ordered_count nodes nodes node_inj node_inj f
  have hsum : (∑ e, ∑ d, if hits (affineDrawing hf hg hx) e d then 1 else 0) =
      2 * Upper.count f := by
    rw [← eq]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
    change (if hits (affineDrawing hf hg hx) e d then 1 else 0) =
      if free e d then bit (f (src e)) (f (dst e)) (f (src d)) (f (dst d)) else 0
    by_cases h : free e d
    · have iff : hits (affineDrawing hf hg hx) e d ↔
          Cross (f (src e)) (f (dst e)) (f (src d)) (f (dst d)) :=
        (and_iff_right h).trans (affine_cross hf h)
      simp [h,iff,bit]
    · simp [hits,h]
  unfold count
  rw [hsum]
  omega

theorem attained (m n : ℕ) : ∃ D : Drawing m n, count D = Harborth.MainConjecture.H 2 m n := by
  obtain ⟨f,hf,hg,hx,h⟩ := witnessX 2 m n
  exact ⟨affineDrawing hf hg hx,(affine_count hf hg hx).trans ((crossings_eq hf).symm.trans h)⟩

#print axioms affine_count
#print axioms attained
end
end Harborth.Arc
