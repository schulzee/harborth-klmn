import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith

/-!
# Transport of a square root along a path
A continuous path in the complex plane without a zero has a bit: the change of the chosen square
root along a continuous lift (`turn`). This replaces the polygonal arcs and the second copies in
the proof of Lemma `lem:table` of the paper.
-/

namespace Harborth.Transport
noncomputable section
open Set
open scoped Classical
abbrev Bit := ZMod 2

def root (z : ℂ) : ℂ := z ^ ((2 : ℂ)⁻¹)

lemma root_sq (z : ℂ) : root z ^ 2 = z := by
  simp [root]

def tag (u : ℂ) : Bit := if u = root (u ^ 2) then 0 else 1

lemma tag_neg {u : ℂ} (h : u ≠ 0) : tag (-u) = tag u + 1 := by
  have t := sq_eq_sq_iff_eq_or_eq_neg.mp (root_sq (u ^ 2))
  unfold tag
  rw [neg_sq]
  have ne : -u ≠ u := neg_ne_self.mpr h
  rcases t with t|t <;> rw [t] <;> simp [ne, ne.symm]
  decide

/-- Correction when the order of the two points is reversed. -/
def twist (z : ℂ) : Bit := tag (Complex.I * root z)

lemma tag_rotate {u : ℂ} (h : u ≠ 0) :
    tag (Complex.I * u) = tag u + twist (u ^ 2) := by
  unfold twist
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (root_sq (u ^ 2)) with t|t
  · rw [t, show tag u = 0 by simp [tag,t], zero_add]
  · have ne : u ≠ -u := (neg_ne_self.mpr h).symm
    rw [t, mul_neg, tag_neg (mul_ne_zero Complex.I_ne_zero h), show tag u = 1 by simp [tag,t,ne]]
    grind

lemma twist_sum {z : ℂ} (h : z ≠ 0) : twist z + twist (-z) = 1 := by
  have n : root z ≠ 0 := by intro e; apply h; rw [← root_sq z, e]; simp
  have a := tag_rotate (mul_ne_zero Complex.I_ne_zero n)
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, tag_neg n, mul_pow, Complex.I_sq,
      root_sq, neg_one_mul, show tag (root z) = 0 by simp [tag, root_sq]] at a
  exact a.symm.trans (zero_add _)

def clip (a b t : ℝ) : ℝ := max a (min b t)

@[fun_prop] lemma continuous_clip (a b : ℝ) : Continuous (clip a b) := by
  unfold clip
  fun_prop

lemma clip_mem {a b : ℝ} (h : a ≤ b) (t : ℝ) : clip a b t ∈ Icc a b :=
  ⟨le_max_left .., max_le h (min_le_left ..)⟩

lemma clip_eq {a b t : ℝ} (h : t ∈ Icc a b) : clip a b t = t := by
  rw [clip, min_eq_right h.2, max_eq_right h.1]

lemma liftRoot {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (p : X) {f : X → ℂ}
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    ∃ u : X → ℂ, Continuous u ∧ ∀ x, u x ^ 2 = f x := by
  obtain ⟨u, ⟨_,hu⟩, _⟩ := (isCoveringMapOn_npow 2 (by norm_num) (𝕜 := ℂ)).existsUnique_continuousMap_lifts
    ⟨f,hf⟩ (a₀ := p) (root_sq (f p)) hn
  exact ⟨u, u.continuous, congrFun hu⟩

variable {a b c : ℝ} {f g : ℝ → ℂ}

structure Lift (f : ℝ → ℂ) (a b : ℝ) (u : ℝ → ℂ) : Prop where
  cont : Continuous u
  sq : ∀ x ∈ Icc a b, u x ^ 2 = f x
  nz : ∀ x ∈ Icc a b, u x ≠ 0

lemma lift_interval (ab : a ≤ b) (hf : Continuous f) (hn : ∀ x ∈ Icc a b, f x ≠ 0) :
    ∃ u, Lift f a b u := by
  obtain ⟨u, hu, he⟩ := liftRoot a (hf.comp (continuous_clip a b)) (fun t => hn _ (clip_mem ab t))
  have e : ∀ x ∈ Icc a b, u x ^ 2 = f x := fun x hx => by simpa [clip_eq hx] using he x
  exact ⟨u, hu, e, fun x hx t => hn x hx (by rw [← e x hx,t]; simp)⟩

lemma Lift.unique {u v : ℝ → ℂ} (ab : a ≤ b) (hu : Lift f a b u) (hv : Lift f a b v)
    (e : u a = v a) : u b = v b := by
  have cl := continuous_clip a b
  have hca := clip_eq (left_mem_Icc.mpr ab)
  have hcb := clip_eq (right_mem_Icc.mpr ab)
  let F : C(ℝ,ℂ) := ⟨fun x => (u (clip a b x)) ^ 2, (hu.cont.comp cl).pow 2⟩
  have hl := (isCoveringMapOn_npow 2 (by norm_num) (𝕜 := ℂ)).existsUnique_continuousMap_lifts
    F (a₀ := a) (e₀ := u (clip a b a)) rfl (fun t => pow_ne_zero 2 (hu.nz _ (clip_mem ab t)))
  have eq := hl.unique (y₁ := (⟨u ∘ clip a b, hu.cont.comp cl⟩ : C(ℝ,ℂ)))
    (y₂ := (⟨v ∘ clip a b, hv.cont.comp cl⟩ : C(ℝ,ℂ))) ⟨rfl,rfl⟩
    ⟨by simp [hca,e], funext fun t => (hv.sq _ (clip_mem ab t)).trans (hu.sq _ (clip_mem ab t)).symm⟩
  simpa [hcb] using DFunLike.congr_fun eq b

def turn (f : ℝ → ℂ) (a b : ℝ) : Bit :=
  if ∃ u, Lift f a b u ∧ tag (u a) + tag (u b) = 0 then 0 else 1

lemma Lift.turn_eq {u : ℝ → ℂ} (h : Lift f a b u) (ab : a ≤ b) :
    turn f a b = tag (u a) + tag (u b) := by
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  unfold turn
  split
  · next hx =>
    obtain ⟨v,hv,e⟩ := hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((h.sq _ ha).trans (hv.sq _ ha).symm) with t|t
    · rw [h.unique ab hv t,t,e]
    · have hneg : Lift f a b (fun x => -v x) :=
        ⟨hv.cont.neg, fun x hx => (neg_sq _).trans (hv.sq x hx), fun x hx => neg_ne_zero.mpr (hv.nz x hx)⟩
      rw [h.unique ab hneg t,t,tag_neg (hv.nz _ ha),tag_neg (hv.nz _ hb)]
      grind
  · next hx =>
    have ne : tag (u a) + tag (u b) ≠ 0 := fun e => hx ⟨u,h,e⟩
    exact ((show ∀ x : Bit, x = 0 ∨ x = 1 by decide) _ |>.resolve_left ne).symm

lemma turn_split (ac : a ≤ c) (cb : c ≤ b) (hf : Continuous f) (hn : ∀ x ∈ Icc a b, f x ≠ 0) :
    turn f a b = turn f a c + turn f c b := by
  obtain ⟨u,h⟩ := lift_interval (ac.trans cb) hf hn
  have cut {s t} (hs : a ≤ s) (ht : t ≤ b) : Lift f s t u :=
    ⟨h.cont,fun x hx => h.sq x (Icc_subset_Icc hs ht hx),fun x hx => h.nz x (Icc_subset_Icc hs ht hx)⟩
  rw [h.turn_eq (ac.trans cb), (cut le_rfl cb).turn_eq ac, (cut ac le_rfl).turn_eq cb]
  grind

lemma turn_neg (ab : a ≤ b) (hf : Continuous f) (hn : ∀ x ∈ Icc a b, f x ≠ 0) :
    turn (fun x => -f x) a b = turn f a b + (twist (f a) + twist (f b)) := by
  obtain ⟨u,h⟩ := lift_interval ab hf hn
  have h' : Lift (fun x => -f x) a b (fun x => Complex.I * u x) :=
    ⟨continuous_const.mul h.cont,fun x hx => by rw [mul_pow, Complex.I_sq,h.sq x hx,neg_one_mul],
      fun x hx => mul_ne_zero Complex.I_ne_zero (h.nz x hx)⟩
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  rw [h'.turn_eq ab,h.turn_eq ab,tag_rotate (h.nz a ha), tag_rotate (h.nz b hb),h.sq a ha,h.sq b hb]
  grind

end
end Harborth.Transport
