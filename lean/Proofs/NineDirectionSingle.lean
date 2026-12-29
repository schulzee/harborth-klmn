import NineDirectionInterp
namespace Harborth.EvenStage.Nine.Direction
open Finset Eight
noncomputable section
variable {K I : Type} {n : ℕ} [Field K] [NeZero n] [Infinite K]
  {u : Ix → K} {O : Finset Ix} (F : Subfield K) (hu : ∀ i, u i ∈ F)
  (s : I → K) (hs : AlgebraicIndependent F s) (S : Finset I) (size : 2*n ≤ S.card)
  (P : Fin n → Fin 3 → K)

def pair (u : Ix → K) (O : Finset Ix) (N : Mask) (Q : Fin 3 → K) (r : Fin 2) : Vec K :=
  fun t => obs u N O 0 3 Q (r,t)

omit [Infinite K] [NeZero n] in
lemma sample_y (i : Ix) (y : K) :
    sample u (atY P y) i = ∑ t, y^t.val * sample u (P t) i := by
  simp only [sample,atY,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [Infinite K] in
lemma pair_cut {N : Mask} {i : Ix} (h : Supported N {i}) (Q : Fin 3 → K) :
    pair u O N Q 0 = sample u Q i • w u O N ∧ pair u O N Q 1 = u i • pair u O N Q 0 := by
  constructor <;> funext t <;> simp [pair,point h]; ring

include hu hs size in
lemma one (inj : Function.Injective u) (W : Fin 2 → Coef K n)
    (N : I → Mask) (x : I → Ix)
    (sup : ∀ a ∈ S, Supported (N a) {x a})
    (eq : ∀ a ∈ S, ∀ r, pair u O (N a) (atY P (s a)) r = atY (W r) (s a)) :
    ∃ B i, Supported B {i} ∧ ∀ y : K, ∀ r, pair u O B (atY P y) r = atY (W r) y := by
  have sl (a) (ha : a ∈ S) : u (x a) • atY (W 0) (s a) = atY (W 1) (s a) := by
    rw [← eq a ha,← eq a ha]
    exact (pair_cut (sup a ha) _).2.symm
  obtain ⟨b,_,e⟩ := slope F s hs S size (W 0) (W 1) (fun a => u (x a)) (fun _ => hu _) sl
  let i := x b
  have rel (y : K) : u i • atY (W 0) y = atY (W 1) y := by
    unfold atY
    rw [smul_sum]
    exact sum_congr rfl fun j _ => (smul_comm _ _ _).trans (congrArg _ (e j))
  let B (a) := cut (N a) i
  have z (a) (ha : a ∈ S) :
      (∑ j, s a ^ j.val * sample u (P j) i) • w u O (B a) = atY (W 0) (s a) := by
    rw [← sample_y]
    by_cases t : x a = i
    · have same : B a = N a := by
        funext p q
        unfold B cut
        split
        · rfl
        · next h => exact (sup a ha p q (by simp [t,h])).symm
      rw [same,← t,← (pair_cut (sup a ha) _).1]
      exact eq a ha _
    have hv : (u (x a) - u i) • atY (W 0) (s a) = 0 := by
      rw [sub_smul,sl a ha,rel,sub_self]
    have hb : B a = fun _ _ => false := by
      funext p q
      unfold B cut
      split
      · next h => exact sup a ha p q (by simp [h,Ne.symm t])
      rfl
    rw [(smul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr (inj.ne t)),hb]
    funext j
    simp [w,obs_apply,raw,project]
  obtain ⟨a,_,sel⟩ := select F s hs S size (W 0) (fun a => w u O (B a))
    (fun _ => w_mem F hu _) (fun j => sample u (P j) i) z
  refine ⟨B a,i,cut_supp _ _,fun y r => ?_⟩
  have e0 : pair u O (B a) (atY P y) 0 = atY (W 0) y := by
    rw [(pair_cut (cut_supp _ _) _).1,sample_y,sum_smul]
    exact sum_congr rfl fun j _ => (mul_smul _ _ _).trans (congrArg _ (sel j))
  fin_cases r
  · exact e0
  exact (pair_cut (cut_supp _ _) _).2.trans ((congrArg (u i • ·) e0).trans (rel y))

#print axioms one
end
end Harborth.EvenStage.Nine.Direction
