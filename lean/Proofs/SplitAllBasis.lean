import SplitAllSelect
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
namespace Harborth.SplitAll.Select
open Finset Matrix Module
noncomputable section
variable {K ι E V : Type} [Field K] [Fintype ι] [Fintype V] [Fintype E]
set_option maxHeartbeats 1600000

lemma left [DecidableEq ι] (M : Matrix V ι K) (inj : Function.Injective M.mulVec) :
    ∃ R : Matrix ι V K, R * M = 1 := by
  classical
  obtain ⟨g,hg⟩ := M.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨LinearMap.toMatrix' g,?_⟩
  have eq := congrArg LinearMap.toMatrix' hg
  simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,LinearMap.toMatrix'_toLin'] using eq

theorem choose_cells (B : Matrix V E K) (F : Matrix E ι K)
    (inj : Function.Injective (B * F).mulVec) :
    ∃ S : Finset E, Function.Injective (B.submatrix id (Subtype.val : ↥S → E)).mulVec ∧
      Function.Injective (F.submatrix (Subtype.val : ↥S → E) id).mulVec := by
  classical
  obtain ⟨R,e⟩ := left _ inj
  let A := fun i j k => (R * B) i k * F k j
  have det : (mat A univ).det ≠ 0 := by
    have eq : mat A univ = (R * B) * F := by ext i j; rfl
    rw [eq,Matrix.mul_assoc,e,det_one]
    exact one_ne_zero
  obtain ⟨S,_,card,ne⟩ := select A _ det
  let U := B.submatrix id (Subtype.val : ↥S → E)
  let W := F.submatrix (Subtype.val : ↥S → E) id
  have eq : mat A S = R * (U * W) := by
    rw [← Matrix.mul_assoc]
    ext i j
    change (∑ k ∈ S, A i j k) = ∑ k : ↥S, A i j k
    exact (Finset.sum_coe_sort S (A i j)).symm
  have one : Function.Injective (mat A S).mulVec := Matrix.mulVec_injective_of_det_ne_zero ne
  rw [eq] at one
  have wi : Function.Injective W.mulVec := by
    intro x y h
    apply one
    simp only [← Matrix.mulVec_mulVec,h]
  have ws : Function.Surjective W.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [LinearMap.finrank_range_of_inj (show Function.Injective W.mulVecLin from wi)]
    simpa using card
  refine ⟨S,?_,wi⟩
  intro x y eq
  obtain ⟨x,rfl⟩ := ws x
  obtain ⟨y,rfl⟩ := ws y
  apply congrArg W.mulVecLin
  apply one
  change U *ᵥ (W *ᵥ x) = U *ᵥ (W *ᵥ y) at eq
  simp only [← Matrix.mulVec_mulVec,eq]

#print axioms choose_cells
end
end Harborth.SplitAll.Select
