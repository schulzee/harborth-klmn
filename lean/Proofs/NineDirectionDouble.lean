import NineDirectionSingle
namespace Harborth.EvenStage.Nine.Direction
open Finset Eight
noncomputable section
variable {K I : Type} {n : ℕ} [Field K] [NeZero n] [Infinite K] [CharP K 2]
  {u : Ix → K} {O : Finset Ix} (F : Subfield K) (hu : ∀ i, u i ∈ F)
  (s : I → K) (hs : AlgebraicIndependent F s) (S : Finset I) (size : 2*n ≤ S.card)
  (P : Fin n → Fin 3 → K)

omit [Infinite K] in
lemma pair_diff (A B : Mask) (Q : Fin 3 → K) (r : Fin 2) :
    pair u O (diff A B) Q r = pair u O A Q r + pair u O B Q r := by
  funext t; simp [pair,obs_diff]

omit [Infinite K] in
lemma separate (N : Mask) {i j : Ix} (Q : Fin 3 → K) :
    pair u O (diff (cut N i) (cut N j)) Q 1 -
    u j • pair u O (diff (cut N i) (cut N j)) Q 0 =
    ((u i - u j) * sample u Q i) • w u O (cut N i) := by
  rw [pair_diff,pair_diff,(pair_cut (cut_supp N i) _).2,(pair_cut (cut_supp N j) _).2,
    (pair_cut (cut_supp N i) _).1]
  module

variable (W : Fin 2 → Coef K n) (N : I → Mask)
  (eq : ∀ a ∈ S, ∀ r, pair u O (N a) (atY P (s a)) r = atY (W r) (s a))
include hu hs size eq
lemma pick {i j : Ix} (ij : i ≠ j) (sup : ∀ a ∈ S, Supported (N a) {i,j}) :
    ∃ a ∈ S, ∀ y : K, ((u i - u j) * sample u (atY P y) i) • w u O (cut (N a) i) =
      atY (W 1) y - u j • atY (W 0) y := by
  let p (t : Fin n) := (u i - u j) * sample u (P t) i
  let L (t : Fin n) := W 1 t - u j • W 0 t
  have lp (y : K) : (∑ t, y ^ t.val * p t) = (u i - u j) * sample u (atY P y) i := by
    rw [sample_y,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold p; ring
  have ll (y : K) : atY L y = atY (W 1) y - u j • atY (W 0) y := by
    simp only [L,atY,smul_sub,sum_sub_distrib,smul_sum]
    exact congrArg (_ - ·) (sum_congr rfl fun _ _ => smul_comm _ _ _)
  have ev (a) (ha : a ∈ S) :
      (∑ t, s a ^ t.val * p t) • w u O (cut (N a) i) = atY L (s a) := by
    rw [lp,ll,← separate,← split_pair ij (sup a ha),eq a ha,eq a ha]
  obtain ⟨a,ha,t⟩ := select F s hs S size L (fun a => w u O (cut (N a) i))
    (fun _ => w_mem F hu _) p ev
  refine ⟨a,ha,fun y => ?_⟩
  rw [← lp,← ll,sum_smul]
  exact sum_congr rfl fun i _ => (mul_smul _ _ _).trans (congrArg _ (t i))

lemma two (inj : Function.Injective u) {i j : Ix} (ij : i ≠ j)
    (sup : ∀ a ∈ S, Supported (N a) {i,j}) :
    ∃ B, Supported B {i,j} ∧ ∀ y : K, ∀ r, pair u O B (atY P y) r = atY (W r) y := by
  obtain ⟨a,_,a1⟩ := pick F hu s hs S size P W N eq ij sup
  obtain ⟨b,_,b1⟩ := pick F hu s hs S size P W N eq ij.symm
    (by rw [pair_comm]; exact sup)
  let B := diff (cut (N a) i) (cut (N b) j)
  refine ⟨B,by simpa using union (cut_supp (N a) i) (cut_supp (N b) j),?_⟩
  intro y r
  let z (k : Fin 2) := pair u O B (atY P y) k - atY (W k) y
  have e : z 1 = u j • z 0 := by
    unfold z B
    have h := a1 y
    rw [← separate,pair_diff,pair_diff,(pair_cut (cut_supp (N a) j) _).2] at h
    rw [pair_diff,pair_diff,(pair_cut (cut_supp (N b) j) _).2]
    rw [smul_add,add_sub_add_right_eq_sub] at h
    rw [smul_sub,smul_add,sub_eq_iff_eq_add.mp h]; abel
  have f : z 1 = u i • z 0 := by
    unfold z B
    have h := b1 y
    rw [← separate,pair_diff,pair_diff,(pair_cut (cut_supp (N b) i) _).2] at h
    rw [pair_diff,pair_diff,(pair_cut (cut_supp (N a) i) _).2]
    rw [smul_add,add_sub_add_right_eq_sub] at h
    rw [smul_sub,smul_add,sub_eq_iff_eq_add.mp h]; abel
  have zz : (u i - u j) • z 0 = 0 := by rw [sub_smul,← e,← f,sub_self]
  have zero := (smul_eq_zero.mp zz).resolve_left (sub_ne_zero.mpr (inj.ne ij))
  apply sub_eq_zero.mp
  change z r = 0
  fin_cases r
  · exact zero
  exact e.trans (by rw [zero,smul_zero])

#print axioms two
end
end Harborth.EvenStage.Nine.Direction
