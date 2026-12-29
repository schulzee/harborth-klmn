import CountSpaceSquare
/-! The dual degree list via a rectangular moment matrix. Covers width 0 and n. -/
namespace Harborth.TwoEven47
open Harborth.EvenStage.Positive.Filtration Harborth.Paper1 Module Polynomial Finset
open scoped Matrix
noncomputable section
variable {k α : Type} [Field k] [Fintype α] {n t : ℕ}
variable (y : Fin n → k) (X : Fin n → Matrix α α k)

def coeffs (k α : Type) [Field k] (t : ℕ) : box k α t ≃ₗ[k] (Fin t × α → k) where
  toFun p i := (p.val i.2).coeff i.1.val
  invFun f := ⟨fun a => ((degreeLTEquiv k t).symm (fun i => f (i,a))).val,
    mem_box.mpr fun a => mem_degreeLT.mp (Subtype.property _)⟩
  map_add' := by intros; funext i; simp
  map_smul' := by intros; funext i; simp
  left_inv p := by
    apply Subtype.ext
    funext a
    exact congrArg Subtype.val ((degreeLTEquiv k t).symm_apply_apply
      ⟨p.val a,mem_degreeLT.mpr (mem_box.mp p.property a)⟩)
  right_inv f := by
    funext i
    exact congrFun ((degreeLTEquiv k t).apply_symm_apply (fun u => f (u,i.2))) i.1

def mat (q J : ℕ) : Matrix (Fin J × α) (Fin q × α) k :=
  Matrix.of fun v u => ∑ i, lagrangeWeight y i * y i ^ (v.1.val + u.1.val) * X i v.2 u.2

omit [Fintype α] in
theorem mirror (q J : ℕ) :
    mat y (fun i => (X i)ᵀ) J q = (mat y X q J)ᵀ := by
  ext a b
  simp only [mat,Matrix.of_apply,Matrix.transpose_apply,add_comm]

theorem expand (q J : ℕ) (p : box k α q) (v : Fin J × α) :
    (mat y X q J).mulVecLin (coeffs k α q p) v =
      moments y (fun i => (X i).mulVecLin) q J p v.1 v.2 := by
  have evp (i : Fin n) (a : α) :
      ev (y i) p.val a = ∑ h : Fin q, coeffs k α q p (h,a) * y i ^ h.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp p.property a)) (y i)
  simp only [mat,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
    moments,LinearMap.coe_mk,AddHom.coe_mk,evp,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [pow_add]; ring

theorem matrix_nullity (q J : ℕ) :
    nullity y (fun i => (X i).mulVecLin) q J =
      (q:ℤ)*Fintype.card α - (mat y X q J).rank := by
  let e := coeffs k α q
  let M := (mat y X q J).mulVecLin
  have eq : LinearMap.ker (moments y (fun i => (X i).mulVecLin) q J) =
      (LinearMap.ker M).comap e.toLinearMap := by
    ext p
    simp only [Submodule.mem_comap,LinearMap.mem_ker,funext_iff,Prod.forall,Pi.zero_apply]
    simp only [M,e,LinearEquiv.coe_coe,expand]
  unfold nullity
  rw [eq,(Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq,
    Submodule.map_comap_eq_of_surjective e.surjective]
  have h := LinearMap.finrank_range_add_finrank_ker M
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin] at h
  zify at h
  change (finrank k (LinearMap.ker M):ℤ) = _ - (finrank k (LinearMap.range M):ℤ)
  omega

#print axioms matrix_nullity
end
end Harborth.TwoEven47
