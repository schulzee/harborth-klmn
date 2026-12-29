import TwoEven47Vander

namespace Harborth.TwoEven47
open Matrix Module LinearMap
noncomputable section
variable {k I J L : Type} [Field k] [Fintype I] [Fintype J] [Fintype L]
    (S : Matrix I I k) (P : Matrix I J k) (Q : Matrix I L k)

def auxSpace : Submodule k (I → k) :=
  ker Pᵀ.mulVecLin ⊓ (LinearMap.range Q.mulVecLin).comap S.mulVecLin

omit [Fintype J] in
theorem block_dim (hq : Function.Injective Q.mulVecLin) :
    finrank k (ker (fromBlocks S Q Pᵀ 0).mulVecLin) = finrank k (auxSpace S P Q) := by
  let B := ker (fromBlocks S Q Pᵀ 0).mulVecLin
  have eqn (x : I ⊕ L → k) : x ∈ B ↔
      S *ᵥ (x ∘ Sum.inl) + Q *ᵥ (x ∘ Sum.inr) = 0 ∧ Pᵀ *ᵥ (x ∘ Sum.inl) = 0 := by
    simp only [B,mem_ker,mulVecLin_apply,fromBlocks_mulVec,zero_mulVec,add_zero]
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i),funext fun j => congrFun h (.inr j)⟩
    · rintro ⟨h,g⟩
      funext i
      cases i <;> simp [h,g]
  let f : B →ₗ[k] (I → k) :=
    { toFun := fun x => x.val ∘ Sum.inl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    change x.val ∘ Sum.inl = 0 at hx
    have h := ((eqn _).mp x.property).1
    rw [hx,mulVec_zero,zero_add] at h
    have hr : x.val ∘ Sum.inr = 0 := hq (by rw [_root_.map_zero]; exact h)
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun hx i
    | inr i => exact congrFun hr i
  have ran : LinearMap.range f = auxSpace S P Q := by
    apply Submodule.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨h,g⟩ := (eqn _).mp x.property
      refine ⟨g, -(x.val ∘ Sum.inr), ?_⟩
      rw [_root_.map_neg]
      exact (eq_neg_of_add_eq_zero_left h).symm
    · rintro ⟨h,z,g⟩
      refine ⟨⟨Sum.elim y (-z), (eqn _).mpr ⟨?_,h⟩⟩,rfl⟩
      change S *ᵥ y + Q *ᵥ (-z) = 0
      rw [mulVec_neg,show Q *ᵥ z = S *ᵥ y from g,add_neg_cancel]
  rw [← ran, finrank_range_of_inj inj]

theorem block_symmetry (hs : Sᵀ = S) (hc : Fintype.card J = Fintype.card L)
    (hp : Function.Injective P.mulVecLin) (hq : Function.Injective Q.mulVecLin) :
    finrank k (auxSpace S P Q) = finrank k (auxSpace S Q P) := by
  rw [← block_dim S P Q hq,← block_dim S Q P hp]
  have h := (fromBlocks S Q Pᵀ 0).mulVecLin.finrank_range_add_finrank_ker
  have g := (fromBlocks S Q Pᵀ 0)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,finrank_pi,Fintype.card_sum] at h g
  rw [rank_transpose,fromBlocks_transpose,transpose_transpose,transpose_zero,hs,hc] at g
  omega

#print axioms block_symmetry
end
end Harborth.TwoEven47
