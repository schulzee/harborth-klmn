import RealTierGeometryCollar

/-! Concatenation and explicit parametrizations of the collar arcs. -/
namespace Harborth.EvenStage.RealTierGeometry.Collar
open Harborth.Upper
noncomputable section
set_option maxHeartbeats 1200000

def Arc (A B : Point) (S : Set Point) :=
  ∃ γ : _root_.Path A B, Function.Injective γ ∧ Set.range γ = S

lemma Arc.trans {A B C : Point} {S T : Set Point} (a : Arc A B S) (b : Arc B C T)
    (only : ∀ z ∈ S, z ∈ T → z = B) : Arc A C (S ∪ T) := by
  obtain ⟨f,fi,rfl⟩ := a
  obtain ⟨g,gi,rfl⟩ := b
  refine ⟨f.trans g,?_,_root_.Path.trans_range _ _⟩
  have endPt (u v : unitInterval) (eq : f u = g v) : (v:ℝ) = 0 := by
    have e := only (f u) ⟨u,rfl⟩ ⟨v,eq.symm⟩
    have k : v = 0 := gi (eq.symm.trans (e.trans g.source.symm))
    rw [k];rfl
  intro x y eq
  rw [_root_.Path.trans_apply,_root_.Path.trans_apply] at eq
  apply Subtype.ext
  split_ifs at eq
  · have e := congrArg Subtype.val (fi eq)
    dsimp at e; linarith
  · have e := endPt _ _ eq
    dsimp at e; linarith
  · have e := endPt _ _ eq.symm
    dsimp at e; linarith
  have e := congrArg Subtype.val (gi eq)
  dsimp at e; linarith

lemma Arc.symm {A B : Point} {S : Set Point} (a : Arc A B S) : Arc B A S := by
  obtain ⟨f,fi,rfl⟩ := a
  exact ⟨f.symm,fi.comp (unitInterval.symm_involutive.injective),f.symm_range⟩

lemma graph (f : ℝ → Point) (hf : Continuous f) (fi : Function.Injective f)
    (a b : ℝ) (lt : a < b) : Arc (f a) (f b) (f '' Set.Icc a b) := by
  let v (t : unitInterval) : ℝ := a + (t:ℝ)*(b-a)
  let γ : _root_.Path (f a) (f b) := {
    toFun := f ∘ v
    continuous_toFun := by unfold v; fun_prop
    source' := by simp [v]
    target' := by simp [v] }
  refine ⟨γ,?_,?_⟩
  · intro t u e
    have z : v t = v u := fi e
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr lt.ne') (add_left_cancel z))
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨v t,⟨?_,?_⟩,rfl⟩ <;> unfold v <;> nlinarith [t.property.1,t.property.2]
  rintro ⟨t,⟨lo,hi⟩,rfl⟩
  let u : unitInterval := ⟨(t-a)/(b-a),div_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr lt.le),
    (div_le_one (sub_pos.mpr lt)).mpr (by linarith)⟩
  refine ⟨u,congrArg f (show v u = t from ?_)⟩
  simp only [v,u,div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')]
  ring

lemma branch_arc (p : ℕ) (s H : ℝ) (h : 1 < H) :
    Arc (row p,0) (row p+s,H) (branch H p s) := by
  let f := fun y : ℝ => (row p+s*min y 1,y)
  have eq : branch H p s = f '' Set.Icc 0 H := by
    ext z
    exact ⟨fun e => ⟨z.2,⟨e.1,e.2.1⟩,Prod.ext e.2.2.symm rfl⟩,
      by rintro ⟨y,⟨a,b⟩,rfl⟩; exact ⟨a,b,rfl⟩⟩
  rw [eq]
  have e := graph f (by unfold f; fun_prop) (fun _ _ a => congrArg Prod.snd a) 0 H (by linarith)
  simpa only [f,min_eq_right h.le,min_eq_left zero_le_one,mul_zero,add_zero,mul_one] using e

lemma roof_arc (h : ℝ) (pos : 1 < h) : Arc (h-1,h) (-h,h) (roof h) := by
  let f := fun x : ℝ => (x,h)
  have eq : roof h = f '' Set.Icc (-h) (h-1) := by
    ext z
    exact ⟨fun e => ⟨z.1,e.2,Prod.ext rfl e.1.symm⟩,
      by rintro ⟨x,e,rfl⟩; exact ⟨rfl,e⟩⟩
  rw [eq]
  exact (graph f (by unfold f; fun_prop) (fun _ _ a => congrArg Prod.fst a) _ _ (by linarith)).symm

lemma west_arc (h : ℝ) (pos : 1 < h) : Arc (-h,h) (-h,-1) (west h) := by
  let f := fun y : ℝ => (-h,y)
  have eq : west h = f '' Set.Icc (-1) h := by
    ext z
    exact ⟨fun e => ⟨z.2,e.2,Prod.ext e.1.symm rfl⟩,
      by rintro ⟨x,e,rfl⟩; exact ⟨rfl,e⟩⟩
  rw [eq]
  exact (graph f (by unfold f; fun_prop) (fun _ _ a => congrArg Prod.snd a) _ _ (by linarith)).symm

theorem south_arc (p : ℕ) (s : Offset) :
    Arc (row p,0) (-height p s,-1) (south p s) := by
  have h := high p s
  have b := branch_arc p (-s.val) _ h
  rw [show row p + -s.val = height p s-1 by unfold height; ring] at b
  refine (b.trans (roof_arc _ h) ?_).trans (west_arc _ h) ?_
  · intro z u v
    exact Prod.ext (by rw [u.2.2,v.1,min_eq_right h.le,mul_one]; unfold height; ring) v.1
  intro z hz hw
  rcases hz with u|u
  · linarith [positive u (nsign s),hw.1]
  exact Prod.ext hw.1 u.1

#print axioms branch_arc
#print axioms south_arc
end
end Harborth.EvenStage.RealTierGeometry.Collar
