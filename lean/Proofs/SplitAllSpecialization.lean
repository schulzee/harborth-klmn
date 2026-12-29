import SplitAllGeneric
import SplitAllMarkedPairing
/-! Proposition 6. A finite specialization lower bound plus a generic crossing
witness forces all strip projections which vanish on this witness to vanish. -/
namespace Harborth.SplitAll.Marked
open Matrix Module LinearMap
noncomputable section
variable {K F A I E : Type} [Field K] [Field F] [CommRing A] [Fintype I] [Fintype E]
set_option maxHeartbeats 1800000

theorem specialize (φ : A →+* K) (hf : Function.Injective φ) (ψ : A →+* F)
    (M : Matrix E I A) : (M.map ψ).rank ≤ (M.map φ).rank := by
  obtain ⟨r,u,v,_,_,nz,Z,h⟩ := Trace.minor (M.map ψ)
  rw [Trace.full_rank _ _ _ nz Z h]
  have ne : (φ.mapMatrix (M.submatrix u v)).det ≠ 0 := by
    rw [← RingHom.map_det]
    apply (map_ne_zero_iff _ hf).mpr
    intro z
    apply nz
    change (ψ.mapMatrix (M.submatrix u v)).det = 0
    rw [← RingHom.map_det,z,map_zero]
  have le := rank_submatrix_le (M.map φ) u v
  have det : ((M.map φ).submatrix u v).det ≠ 0 := ne
  rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)),
    Fintype.card_fin] at le
  exact le

theorem strips_zero (φ : A →+* K) (hf : Function.Injective φ) (ψ : A →+* F)
    (M : Matrix E I A) (rank : Fintype.card I ≤ (M.map ψ).rank+1)
    (v : I → K) (nv : v ≠ 0) (mem : (M.map φ) *ᵥ v = 0)
    {W : Type} [AddCommGroup W] [Module K W] (π : (I → K) →ₗ[K] W) (vanish : π v = 0) :
    finrank K (ker (M.map φ).mulVecLin) = 1 ∧
    (ker (M.map φ).mulVecLin).map π = ⊥ := by
  let S := ker (M.map φ).mulVecLin
  let w : S := ⟨v,mem_ker.mpr mem⟩
  have nw : w ≠ 0 := fun e => nv (congrArg Subtype.val e)
  have dim : finrank K S = 1 := by
    have h := (M.map φ).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi] at h
    change (M.map φ).rank + finrank K S = Fintype.card I at h
    have le := specialize φ hf ψ M
    have pos : 0 < finrank K S := Module.finrank_pos_iff.mpr ⟨w,0,nw⟩
    omega
  refine ⟨dim,eq_bot_iff.mpr ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨c,e⟩ := (finrank_eq_one_iff_of_nonzero' w nw).mp dim ⟨z,hz⟩
  have zc : c • v = z := congrArg Subtype.val e
  rw [← zc,map_smul,vanish,smul_zero]
  exact Submodule.zero_mem _
#print axioms strips_zero
end
end Harborth.SplitAll.Marked
