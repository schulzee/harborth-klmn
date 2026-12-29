import SplitAllBudget
import SplitAllSubstitution
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Matrix Module LinearMap
noncomputable section
variable {K F H I J : Type} [Field K] [Field F] [Fintype I] [Fintype J] [Fintype H]
set_option maxHeartbeats 1800000

lemma full_rank {r : ℕ} (A : Matrix J I K) (u : Fin r → J) (v : Fin r → I)
    (det : (A.submatrix u v).det ≠ 0) (Z : Matrix (Fin r) I K) (eq : A.submatrix _root_.id v * Z = A) :
    A.rank = r := by
  apply le_antisymm
  · exact (congrArg Matrix.rank eq.symm).le.trans ((rank_mul_le_left _ _).trans
      ((rank_le_card_width _).trans (Fintype.card_fin r).le))
  have h := rank_submatrix_le A u v
  rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)),
    Fintype.card_fin] at h
  exact h

theorem stable_rank (φ : K →+* F) (A : Matrix J I K) : (A.map φ).rank = A.rank := by
  obtain ⟨r,u,v,_,_,nz,Z,h⟩ := minor A
  rw [full_rank A u v nz Z h]
  apply full_rank _ u v _ (Z.map φ)
  · change (A.submatrix _root_.id v).map φ * Z.map φ = _
    rw [← Matrix.map_mul,h]
  change (φ.mapMatrix (A.submatrix u v)).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff _ φ.injective).mpr nz

def right : (H ⊕ I → K) →ₗ[K] (I → K) where
  toFun x := x ∘ Sum.inr
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def projected (B : Matrix J H K) (A : Matrix J I K) :=
  (ker (fromCols B A).mulVecLin).map right

lemma projected_iff (B : Matrix J H K) (A : Matrix J I K) (y : I → K) :
    y ∈ projected B A ↔ ∃ z, B *ᵥ z + A *ᵥ y = 0 := by
  constructor
  · rintro ⟨z,h,rfl⟩
    have hh : (fromCols B A).mulVecLin z = 0 := mem_ker.mp h
    rw [mulVecLin_apply,fromCols_mulVec] at hh
    exact ⟨z ∘ Sum.inl,hh⟩
  rintro ⟨z,h⟩
  exact ⟨Sum.elim z y,mem_ker.mpr (by rw [mulVecLin_apply,fromCols_mulVec_sumElim,h]),rfl⟩

omit [Fintype J] in
theorem count_projected (B : Matrix J H K) (A : Matrix J I K) :
    finrank K (projected B A) + (fromCols B A).rank = Fintype.card I + B.rank := by
  have eq : (ker right).map (fromCols B A).mulVecLin = LinearMap.range B.mulVecLin := by
    ext y
    constructor
    · rintro ⟨z,h,rfl⟩
      have z0 : z ∘ Sum.inr = 0 := mem_ker.mp h
      exact ⟨z ∘ Sum.inl,by rw [mulVecLin_apply,mulVecLin_apply,fromCols_mulVec,z0,mulVec_zero,add_zero]⟩
    rintro ⟨z,rfl⟩
    exact ⟨Sum.elim z 0,mem_ker.mpr rfl,by rw [mulVecLin_apply,fromCols_mulVec_sumElim,mulVec_zero,add_zero];rfl⟩
  have surj : Function.Surjective (right (H:=H) (I:=I) (K:=K)) :=
    fun y => ⟨Sum.elim 0 y,rfl⟩
  have e := Projection.projected right (fromCols B A).mulVecLin
  rw [eq,LinearMap.range_eq_top.mpr surj,finrank_top,finrank_pi] at e
  exact e

theorem stable (φ : K →+* F) (B : Matrix J H K) (A : Matrix J I K) :
    finrank F (projected (B.map φ) (A.map φ)) = finrank K (projected B A) := by
  have e := count_projected (B.map φ) (A.map φ)
  have h : fromCols (B.map φ) (A.map φ) = (fromCols B A).map φ := by
    ext i j;cases j <;> rfl
  rw [h,stable_rank,stable_rank,← count_projected B A] at e
  exact Nat.add_right_cancel e

#print axioms stable
end
end Harborth.SplitAll.Trace
