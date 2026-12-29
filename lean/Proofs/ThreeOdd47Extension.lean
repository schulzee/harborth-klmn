import ThreeOdd47Grid
import Even47Rank

/-! Scalar extension for the two rectangular systems of #257 (3).
Project away the multipliers and subtract their entire kernel. No rank
condition on the zero constraints is needed, even at the last level. -/
namespace Harborth.ThreeOdd47
open Matrix Module LinearMap
noncomputable section
variable {k L I J R T : Type} [Field k] [Field L]
  [Fintype I] [Fintype J] [Fintype R] [Fintype T]
  (A : Matrix R I k) (M : Matrix J I k) (C : Matrix J T k)

def coeffs := ker A.mulVecLin ⊓ (LinearMap.range C.mulVecLin).comap M.mulVecLin

omit [Fintype J] [Fintype R] in
theorem multiplier_kernel :
    finrank k (ker (fromBlocks M C A 0).mulVecLin) =
      finrank k (coeffs A M C) + finrank k (ker C.mulVecLin) := by
  let B := ker (fromBlocks M C A 0).mulVecLin
  have eqn (x : I ⊕ T → k) : x ∈ B ↔
      M *ᵥ (x ∘ Sum.inl) + C *ᵥ (x ∘ Sum.inr) = 0 ∧ A *ᵥ (x ∘ Sum.inl) = 0 := by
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
  have ran : LinearMap.range f = coeffs A M C := by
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
      change M *ᵥ y + C *ᵥ (-z) = 0
      rw [mulVec_neg,show C *ᵥ z = M *ᵥ y from g,add_neg_cancel]
  let γ : ker f →ₗ[k] (T → k) :=
    { toFun := fun x => x.val.val ∘ Sum.inr
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have ht : Function.Injective γ := by
    intro x y hx
    apply Subtype.ext; apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun ((mem_ker.mp x.property).trans (mem_ker.mp y.property).symm) i
    | inr i => exact congrFun hx i
  have rt : LinearMap.range γ = ker C.mulVecLin := by
    apply Submodule.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      have h := ((eqn _).mp x.val.property).1
      have z : x.val.val ∘ Sum.inl = 0 := mem_ker.mp x.property
      rw [z,mulVec_zero,zero_add] at h
      exact h
    · intro h
      have b : Sum.elim (0 : I → k) y ∈ B := by
        apply (eqn _).mpr
        change M *ᵥ (0:I → k) + C *ᵥ y = 0 ∧ A *ᵥ (0:I → k) = 0
        rw [mulVec_zero,zero_add,mulVec_zero]
        exact ⟨h,rfl⟩
      exact ⟨⟨⟨_,b⟩,mem_ker.mpr rfl⟩,rfl⟩
  rw [← ran,← rt,finrank_range_of_inj ht,f.finrank_range_add_finrank_ker]

theorem extend_coeffs (φ : k →+* L) :
    finrank L (coeffs (A.map φ) (M.map φ) (C.map φ)) = finrank k (coeffs A M C) := by
  have e : (fromBlocks M C A 0).map φ = fromBlocks (M.map φ) (C.map φ) (A.map φ) 0 := by
    ext i j
    cases i <;> cases j <;> simp
  have h := Even47.extend_nullity φ (fromBlocks M C A 0)
  rw [e,multiplier_kernel,multiplier_kernel,Even47.extend_nullity] at h
  exact Nat.add_right_cancel h

#print axioms extend_coeffs
end
end Harborth.ThreeOdd47
