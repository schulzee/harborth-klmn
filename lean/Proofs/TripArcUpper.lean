import TripArc

/-! An affine realization of a generic straight-line placement as a drawing
    by continuous injective arcs, with exactly the same crossing count. -/
namespace Harborth.TripArc
open Harborth.Upper Harborth.MainConjecture
open scoped Classical
noncomputable section
variable {l m n : ℕ} {f : Place l m n} {e d g : Edge l m n}

lemma diff_ends (e : Edge l m n) : (ends e).1 ≠ (ends e).2 :=
  fun h => edge_color e (congrArg color h)

lemma ends_inj : Function.Injective (@ends l m n) := by
  intro e d
  rcases e with ⟨i,j⟩ | (⟨i,j⟩|⟨i,j⟩) <;>
    rcases d with ⟨k,r⟩ | (⟨k,r⟩|⟨k,r⟩) <;> simp [ends]

lemma no_reverse (e d : Edge l m n) :
    (ends e).1 = (ends d).2 → (ends e).2 ≠ (ends d).1 := by
  rcases e with ⟨i,j⟩ | (⟨i,j⟩|⟨i,j⟩) <;>
    rcases d with ⟨k,r⟩ | (⟨k,r⟩|⟨k,r⟩) <;> simp [ends]

def affineArc (f : Place l m n) (e : Edge l m n) (t : unitInterval) :=
  Upper.line (f ((ends e).1)) (f ((ends e).2)) t

@[simp] lemma affine_start (f : Place l m n) (e : Edge l m n) :
    affineArc f e 0 = f ((ends e).1) := by simp [affineArc, Upper.line]

@[simp] lemma affine_finish (f : Place l m n) (e : Edge l m n) :
    affineArc f e 1 = f ((ends e).2) := by simp [affineArc, Upper.line]

lemma affine_simple (hx : Function.Injective fun i => (f i).1)
    : Function.Injective (affineArc f e) := by
  intro a b eq
  apply Subtype.ext
  have h := congrArg Prod.fst eq
  simp only [affineArc, Upper.line] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ((a : ℝ)-b) * ((f ((ends e).1)).1 - (f ((ends e).2)).1) = 0
    by linear_combination -h)).resolve_right
  exact sub_ne_zero.mpr (hx.ne (diff_ends e))

lemma affine_avoid (hf : Valid f) {v : V l m n}
    (a : v ≠ (ends e).1) (b : v ≠ (ends e).2) : f v ∉ Set.range (affineArc f e) := by
  rintro ⟨t,h⟩
  apply hf.2 _ _ _ (edge_color e) a b
  rw [← h]
  exact det_self _ _ _

private lemma end_or {v : V l m n} (hf : Valid f) 
    (z : det (f ((ends d).1)) (f ((ends d).2)) (f v) = 0) : v = (ends d).1 ∨ v = (ends d).2 := by
  by_contra! h
  exact hf.2 _ _ _ (edge_color d) h.1 h.2 z

lemma affine_once (hf : Valid f) (ne : e ≠ d) :
    (Set.range (affineArc f e) ∩ Set.range (affineArc f d)).Subsingleton := by
  have atD (t : unitInterval) (h : affineArc f e t ∈ Set.range (affineArc f d)) :
      (1-(t : ℝ)) * det (f ((ends d).1)) (f ((ends d).2)) (f ((ends e).1)) +
        t * det (f ((ends d).1)) (f ((ends d).2)) (f ((ends e).2)) = 0 := by
    obtain ⟨u,hu⟩ := h
    rw [← det_line, ← show affineArc f d u = Upper.line _ _ t from hu]
    exact det_self _ _ _
  rintro _ ⟨⟨t,rfl⟩,ht⟩ _ ⟨⟨u,rfl⟩,hu⟩
  by_cases same : t = u
  · rw [same]
  have tu : (t : ℝ) - u ≠ 0 := sub_ne_zero.mpr (fun h => same (Subtype.ext h))
  have h₁ : det (f ((ends d).1)) (f ((ends d).2)) (f ((ends e).1)) = 0 := by
    apply (mul_eq_zero.mp (show ((t : ℝ)-u) * _ = 0 from ?_)).resolve_left tu
    linear_combination (t : ℝ) * atD u hu - (u : ℝ) * atD t ht
  have h₂ : det (f ((ends d).1)) (f ((ends d).2)) (f ((ends e).2)) = 0 := by
    apply (mul_eq_zero.mp (show ((t : ℝ)-u) * _ = 0 from ?_)).resolve_left tu
    linear_combination (1-(u : ℝ)) * atD t ht - (1-(t : ℝ)) * atD u hu
  exfalso
  have diff : (ends e).1 ≠ (ends e).2 := fun h => edge_color e (congrArg color h)
  rcases end_or hf h₁ with a|a <;> rcases end_or hf h₂ with b|b
  · exact diff (a.trans b.symm)
  · exact ne (ends_inj (Prod.ext a b))
  · exact no_reverse e d a b
  · exact diff (a.trans b.symm)

lemma affine_incident (hf : Valid f) 
    (ne : e ≠ d) (h : ¬ Separate e d) (z : Point)
    (hz : z ∈ Set.range (affineArc f e)) (hdz : z ∈ Set.range (affineArc f d)) :
    z = f ((ends e).1) ∨ z = f ((ends e).2) := by
  have unique := affine_once hf ne
  have touch : (ends e).1 = (ends d).1 ∨ (ends e).2 = (ends d).2 ∨
      (ends e).1 = (ends d).2 ∨ (ends e).2 = (ends d).1 := by
    unfold Separate at h
    tauto
  rcases touch with a|a|a|a
  · exact .inl (unique ⟨hz,hdz⟩ ⟨⟨0,affine_start _ _⟩,⟨0,by rw [affine_start,a]⟩⟩)
  · exact .inr (unique ⟨hz,hdz⟩ ⟨⟨1,affine_finish _ _⟩,⟨1,by rw [affine_finish,a]⟩⟩)
  · exact .inl (unique ⟨hz,hdz⟩ ⟨⟨0,affine_start _ _⟩,⟨1,by rw [affine_finish,a]⟩⟩)
  · exact .inr (unique ⟨hz,hdz⟩ ⟨⟨1,affine_finish _ _⟩,⟨0,by rw [affine_start,a]⟩⟩)

lemma affine_no_triple (hg : General f) (a : Separate e d) (b : Separate d g) (c : Separate e g)
    (z : Point) (hz : z ∈ Set.range (affineArc f e)) (hdz : z ∈ Set.range (affineArc f d)) :
    z ∉ Set.range (affineArc f g) := by
  obtain ⟨t,ht⟩ := hz
  obtain ⟨u,hu⟩ := hdz
  rintro ⟨v,hv⟩
  let ix : Fin 6 → V l m n := ![(ends e).1,(ends e).2,(ends d).1,(ends d).2,(ends g).1,(ends g).2]
  have inj : Function.Injective ix := by
    have e' := diff_ends e
    have d' := diff_ends d
    have g' := diff_ends g
    obtain ⟨a₁,a₂,a₃,a₄⟩ := a
    obtain ⟨b₁,b₂,b₃,b₄⟩ := b
    obtain ⟨c₁,c₂,c₃,c₄⟩ := c
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ix, e',d',g',e'.symm,d'.symm,g'.symm,
        a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,c₃,c₄,
        a₁.symm,a₂.symm,a₃.symm,a₄.symm,b₁.symm,b₂.symm,b₃.symm,b₄.symm,
        c₁.symm,c₂.symm,c₃.symm,c₄.symm]
  exact no_three hg ⟨ix,inj⟩ t u v (ht.trans hv.symm) (hu.trans hv.symm)

def affineDrawing (hf : Valid f) (hg : General f)
    (hx : Function.Injective fun i => (f i).1) : Drawing l m n where
  pos := f
  inj := hf.1
  arc := affineArc f
  cont := by intro e; unfold affineArc Upper.line; fun_prop
  simple := fun _ => affine_simple hx
  start := affine_start f
  finish := affine_finish f
  noVertex := fun _ _ a b => affine_avoid hf a b
  incident := fun _ _ ne h => affine_incident hf ne h
  once := fun _ _ h => affine_once hf (fun t => h.1 (congrArg (fun i => (ends i).1) t))
  noTriple := fun _ _ _ a b c => affine_no_triple hg a b c

private lemma interior_at (hf : Valid f) 
    (a : (ends e).1 ≠ (ends d).1) (b : (ends e).1 ≠ (ends d).2) (c : (ends e).2 ≠ (ends d).1) (k : (ends e).2 ≠ (ends d).2)
    {t : unitInterval} (h : affineArc f e t ∈ Set.range (affineArc f d)) :
    0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  refine ⟨lt_of_le_of_ne t.property.1 ?_,lt_of_le_of_ne t.property.2 ?_⟩
  · intro h₀
    rw [show t = 0 from Subtype.ext h₀.symm,affine_start] at h
    exact affine_avoid hf a b h
  · intro h₁
    rw [show t = 1 from Subtype.ext h₁,affine_finish] at h
    exact affine_avoid hf c k h

lemma affine_cross (hf : Valid f) (h : Separate e d) :
    ¬ Disjoint (Set.range (affineArc f e)) (Set.range (affineArc f d)) ↔
      Meet (f ((ends e).1)) (f ((ends e).2)) (f ((ends d).1)) (f ((ends d).2)) := by
  obtain ⟨a,b,c,k⟩ := h
  rw [Set.not_disjoint_iff]
  constructor
  · rintro ⟨z,⟨t,ht⟩,⟨u,hu⟩⟩
    have eq := ht.trans hu.symm
    have i := interior_at hf a b c k (t := t) ⟨u,eq.symm⟩
    have j := interior_at hf a.symm c.symm b.symm k.symm (t := u) ⟨t,eq⟩
    exact ⟨t,u,i.1,i.2,j.1,j.2,eq⟩
  · rintro ⟨t,u,i,j,r,s,eq⟩
    exact ⟨_,⟨⟨t,i.le,j.le⟩,rfl⟩,⟨⟨u,r.le,s.le⟩,eq.symm⟩⟩

theorem affine_count (hf : Valid f) (hg : General f)
    (hx : Function.Injective fun i => (f i).1) :
    count (affineDrawing hf hg hx) = crossings f := by
  unfold count crossings
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases h : Separate e d
  · have iff : hits (affineDrawing hf hg hx) e d ↔ Intersects f e d :=
      (and_iff_right h).trans ((affine_cross hf h).trans (and_iff_right h).symm)
    simp only [iff]
  · simp [hits,Intersects,h]

theorem witness (l m n : ℕ) : ∃ D : Drawing l m n, count D = H l m n := by
  obtain ⟨f,hf,hg,hx,h⟩ := witnessX l m n
  exact ⟨affineDrawing hf hg hx,(affine_count hf hg hx).trans h⟩

theorem cr_le_rectilinear (l m n : ℕ) : cr l m n ≤ Upper.rectilinear l m n := by
  obtain ⟨f,hf,hg,h⟩ := Upper.witness l m n
  have mem : Upper.rectilinear l m n ∈ {k | ∃ g : Place l m n, Valid g ∧ General g ∧ crossings g = k} :=
    Nat.sInf_mem ⟨_,f,hf,hg,h⟩
  obtain ⟨g,hg,_,eq⟩ := mem
  obtain ⟨u,v,j,i,k⟩ := perturbCrossings hg
  exact (cr_le_count (affineDrawing v j i)).trans_eq ((affine_count v j i).trans (k.trans eq))

theorem cr_le_H (l m n : ℕ) : cr l m n ≤ H l m n :=
  (cr_le_rectilinear l m n).trans (rectilinear_le l m n)

#print axioms witness
#print axioms cr_le_rectilinear
#print axioms cr_le_H
end
end Harborth.TripArc
