import BipDefs

/-! An affine realization of a generic straight-line placement as a drawing
    by continuous injective arcs, with exactly the same crossing count. -/
namespace Harborth.Bip
open Harborth.Upper Harborth.MainConjecture
open scoped Classical
noncomputable section
variable {m n : ℕ} {f : Place 0 m n} {e d g : Edge m n}

private def src (e : Edge m n) : V 0 m n := .inr (.inl e.1)
private def dst (e : Edge m n) : V 0 m n := .inr (.inr e.2)

private lemma colours (e : Edge m n) : color (src e) ≠ color (dst e) := by
  simp [color, src, dst]

private lemma free_endpoints (h : Indep e d) :
    src e ≠ src d ∧ src e ≠ dst d ∧ dst e ≠ src d ∧ dst e ≠ dst d := by
  simp [src, dst, h.1, h.2]

def affineArc (f : Place 0 m n) (e : Edge m n) (t : unitInterval) :=
  Upper.line (f (src e)) (f (dst e)) t

@[simp] lemma affine_start (f : Place 0 m n) (e : Edge m n) :
    affineArc f e 0 = f (src e) := by simp [affineArc, Upper.line]

@[simp] lemma affine_finish (f : Place 0 m n) (e : Edge m n) :
    affineArc f e 1 = f (dst e) := by simp [affineArc, Upper.line]

lemma affine_simple (hx : Function.Injective fun i => (f i).1)
    : Function.Injective (affineArc f e) := by
  intro a b eq
  apply Subtype.ext
  have h := congrArg Prod.fst eq
  simp only [affineArc, Upper.line] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ((a : ℝ)-b) * ((f (src e)).1 - (f (dst e)).1) = 0
    by linear_combination -h)).resolve_right
  exact sub_ne_zero.mpr (hx.ne (fun h => colours e (congrArg color h)))

lemma affine_avoid (hf : Valid f) {v : V 0 m n}
    (a : v ≠ src e) (b : v ≠ dst e) : f v ∉ Set.range (affineArc f e) := by
  rintro ⟨t,h⟩
  apply hf.2 _ _ _ (colours e) a b
  rw [← h]
  exact det_self _ _ _

private lemma end_or {v : V 0 m n} (hf : Valid f)
    (z : det (f (src d)) (f (dst d)) (f v) = 0) : v = src d ∨ v = dst d := by
  by_contra! h
  exact hf.2 _ _ _ (colours d) h.1 h.2 z

lemma affine_once (hf : Valid f) (ne : e ≠ d) :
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
  have diff : src e ≠ dst e := fun h => colours e (congrArg color h)
  rcases end_or hf h₁ with a|a <;> rcases end_or hf h₂ with b|b
  · exact diff (a.trans b.symm)
  · exact ne (Prod.ext (by simpa [src] using a) (by simpa [dst] using b))
  · simp [src,dst] at a
  · exact diff (a.trans b.symm)

lemma affine_incident (hf : Valid f)
    (ne : e ≠ d) (h : ¬ Indep e d) (z : Point)
    (hz : z ∈ Set.range (affineArc f e)) (hdz : z ∈ Set.range (affineArc f d)) :
    z = f (src e) ∨ z = f (dst e) := by
  have unique := affine_once hf ne
  have adj : src e = src d ∨ dst e = dst d := by
    simp [src,dst]
    unfold Indep at h
    tauto
  rcases adj with a|a
  · exact .inl (unique ⟨hz,hdz⟩ ⟨⟨0,affine_start _ _⟩,⟨0,by rw [affine_start,a]⟩⟩)
  · exact .inr (unique ⟨hz,hdz⟩ ⟨⟨1,affine_finish _ _⟩,⟨1,by rw [affine_finish,a]⟩⟩)

private lemma diff_ends (e : Edge m n) : src e ≠ dst e :=
  fun h => colours e (congrArg color h)

lemma affine_no_triple (hg : General f) (a : Indep e d) (b : Indep d g) (c : Indep e g)
    (z : Point) (hz : z ∈ Set.range (affineArc f e)) (hdz : z ∈ Set.range (affineArc f d)) :
    z ∉ Set.range (affineArc f g) := by
  obtain ⟨t,ht⟩ := hz
  obtain ⟨u,hu⟩ := hdz
  rintro ⟨v,hv⟩
  let ix : Fin 6 → V 0 m n := ![src e,dst e,src d,dst d,src g,dst g]
  have inj : Function.Injective ix := by
    have e' := diff_ends e
    have d' := diff_ends d
    have g' := diff_ends g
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
  pos := fun v => f (.inr v)
  inj := fun _ _ eq => Sum.inr.inj (hf.1 eq)
  arc := affineArc f
  cont := by intro e; unfold affineArc Upper.line; fun_prop
  simple := fun _ => affine_simple hx
  start := affine_start f
  finish := affine_finish f
  noVertex := by
    intro e v a b
    exact affine_avoid hf (v := .inr v) (fun h => a (Sum.inr.inj h))
      (fun h => b (Sum.inr.inj h))
  incident := fun _ _ ne h => affine_incident hf ne h
  once := fun _ _ h => affine_once hf (fun t => h.1 (congrArg Prod.fst t))
  noTriple := fun _ _ _ a b c => affine_no_triple hg a b c

private lemma interior_at (hf : Valid f)
    (a : src e ≠ src d) (b : src e ≠ dst d) (c : dst e ≠ src d) (k : dst e ≠ dst d)
    {t : unitInterval} (h : affineArc f e t ∈ Set.range (affineArc f d)) :
    0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  refine ⟨lt_of_le_of_ne t.property.1 ?_,lt_of_le_of_ne t.property.2 ?_⟩
  · intro h₀
    rw [show t = 0 from Subtype.ext h₀.symm,affine_start] at h
    exact affine_avoid hf a b h
  · intro h₁
    rw [show t = 1 from Subtype.ext h₁,affine_finish] at h
    exact affine_avoid hf c k h

lemma affine_cross (hf : Valid f) (h : Indep e d) :
    ¬ Disjoint (Set.range (affineArc f e)) (Set.range (affineArc f d)) ↔
      Cross (f (src e)) (f (dst e)) (f (src d)) (f (dst d)) := by
  obtain ⟨a,b,c,k⟩ := free_endpoints h
  rw [← meet_iff (hf.2 _ _ _ (colours d) a b)
    (hf.2 _ _ _ (colours e) a.symm c.symm),Set.not_disjoint_iff]
  constructor
  · rintro ⟨z,⟨t,ht⟩,⟨u,hu⟩⟩
    have eq := ht.trans hu.symm
    have i := interior_at hf a b c k (t := t) ⟨u,eq.symm⟩
    have j := interior_at hf a.symm c.symm b.symm k.symm (t := u) ⟨t,eq⟩
    exact ⟨t,u,i.1,i.2,j.1,j.2,eq⟩
  · rintro ⟨t,u,i,j,r,s,eq⟩
    exact ⟨_,⟨⟨t,i.le,j.le⟩,rfl⟩,⟨⟨u,r.le,s.le⟩,eq.symm⟩⟩

/-- Insert an empty part in the straight-line model. Its other two edge
    blocks are empty, and the middle block has the bipartite orientation. -/
private def asEdge (e : Edge m n) : Upper.Edge 0 m n := .inr (.inl e)

lemma affine_meet (hf : Valid f) (hg : General f)
    (hx : Function.Injective fun i => (f i).1) (e d : Edge m n) :
    meet (affineDrawing hf hg hx) e d ↔ Upper.Intersects f (asEdge e) (asEdge d) := by
  by_cases h : Indep e d
  · rw [intersects_iff hf]
    exact (and_iff_right h).trans (affine_cross hf h)
  · have s : ¬ Upper.Separate (asEdge e) (asEdge d) := by
      simpa [Upper.Separate,asEdge,ends,Indep] using h
    simp [meet,h,Intersects,s]

theorem affine_count (hf : Valid f) (hg : General f)
    (hx : Function.Injective fun i => (f i).1) :
    count (affineDrawing hf hg hx) = Upper.crossings f := by
  unfold count Upper.crossings
  simp only [Fintype.sum_sum_type, Fintype.sum_empty, zero_add, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [affine_meet hf hg hx, asEdge]

theorem H_empty (m n : ℕ) : H 0 m n = Z m n := by simp [H,Z,z]

def Straight (D : Drawing m n) : Prop := ∀ e t,
  D.arc e t = Upper.line (D.pos (.inl e.1)) (D.pos (.inr e.2)) t

theorem attained_straight (M N : ℕ) : ∃ D : Drawing M N, Straight D ∧ count D = Z M N := by
  obtain ⟨f,hf,hg,hx,h⟩ := witnessX 0 M N
  exact ⟨affineDrawing hf hg hx, fun _ _ => rfl,
    (affine_count hf hg hx).trans (h.trans (H_empty M N))⟩

theorem attained (M N : ℕ) : ∃ D : Drawing M N, count D = Z M N := by
  obtain ⟨D,_,h⟩ := attained_straight M N
  exact ⟨D,h⟩

theorem cr_le_rectilinear (M N : ℕ) : cr M N ≤ Upper.rectilinear 0 M N := by
  apply le_csInf
  · obtain ⟨f,hf,hg,h⟩ := witness 0 M N
    exact ⟨_,f,hf,hg,h⟩
  · rintro k ⟨f,hf,_,rfl⟩
    obtain ⟨g,v,j,i,h⟩ := perturbCrossings hf
    exact Nat.sInf_le (s := Set.range (@count M N)) ⟨affineDrawing v j i,
      (affine_count v j i).trans h⟩

theorem rectilinear_le_Z (M N : ℕ) : Upper.rectilinear 0 M N ≤ Z M N :=
  (Upper.rectilinear_le 0 M N).trans_eq (H_empty M N)

theorem rectilinear_eq_of_lower (lower : Z m n ≤ cr m n) :
    Upper.rectilinear 0 m n = Z m n :=
  le_antisymm (rectilinear_le_Z m n) (lower.trans (cr_le_rectilinear m n))

#print axioms attained
#print axioms attained_straight
#print axioms cr_le_rectilinear
#print axioms rectilinear_eq_of_lower
end
end Harborth.Bip
