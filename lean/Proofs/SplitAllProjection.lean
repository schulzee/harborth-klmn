import SplitAllStageOrders
/-! Cards 142 §2 and 129 §3.1. Exact dimensions of the projected crossing
kernel and its intersection with the bracket kernel, and the dual edit test. -/
namespace Harborth.SplitAll.Projection
open Module LinearMap
noncomputable section
variable {K W U V Z : Type} [Field K]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

theorem consequence (C : W →ₗ[K] U) (f : W →ₗ[K] V) :
    (∀ x, C x = 0 → f x = 0) ↔ ∃ g : U →ₗ[K] V, f = g.comp C := by
  constructor
  · intro h
    have le : ker C ≤ ker f := fun x e => mem_ker.mpr (h x (mem_ker.mp e))
    let t := ((ker C).liftQ f le).comp C.quotKerEquivRange.symm.toLinearMap
    obtain ⟨g,hg⟩ := t.exists_extend
    refine ⟨g,?_⟩
    ext x
    change f x = g (C x)
    have e : C x ∈ range C := mem_range_self _ _
    rw [show g (C x) = t ⟨C x,e⟩ from LinearMap.congr_fun hg ⟨C x,e⟩]
    simp [t,quotKerEquivRange_symm_apply_image]
  rintro ⟨g,rfl⟩ x h
  simp [h]

variable [FiniteDimensional K W]

lemma count (π : W →ₗ[K] V) (S : Submodule K W) :
    finrank K (S.map π) + finrank K (S ⊓ ker π : Submodule K W) = finrank K S := by
  have eq : (ker (π.comp S.subtype)).map S.subtype = S ⊓ ker π := by
    ext x
    constructor
    · rintro ⟨y,e,rfl⟩
      exact ⟨y.property,mem_ker.mpr (mem_ker.mp e)⟩
    rintro ⟨xS,h⟩
    exact ⟨⟨x,xS⟩,mem_ker.mpr (mem_ker.mp h),rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq ]
  have eqr : range (π.comp S.subtype) = S.map π := by rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← eqr]
  exact (π.comp S.subtype).finrank_range_add_finrank_ker

theorem projected (π : W →ₗ[K] V) (C : W →ₗ[K] U) :
    finrank K ((ker C).map π) + finrank K (range C) =
    finrank K (range π) + finrank K ((ker π).map C) := by
  have h := count π (ker C)
  have k := count C (ker π)
  rw [inf_comm] at k
  have := π.finrank_range_add_finrank_ker
  have := C.finrank_range_add_finrank_ker
  omega

theorem stacked (π : W →ₗ[K] V) (C : W →ₗ[K] U) (B : V →ₗ[K] Z) :
    finrank K ((ker C).map π ⊓ ker B : Submodule K V) +
      finrank K (range (C.prod (B.comp π))) =
    finrank K (range π) + finrank K ((ker π).map C) := by
  have eq : (ker (C.prod (B.comp π))).map π = (ker C).map π ⊓ ker B := by
    rw [ker_prod]
    ext v
    constructor
    · rintro ⟨x,⟨e,h⟩,rfl⟩
      exact ⟨⟨x,e,rfl⟩,mem_ker.mpr (mem_ker.mp h)⟩
    rintro ⟨⟨x,e,rfl⟩,h⟩
    exact ⟨x,⟨e,mem_ker.mpr (mem_ker.mp h)⟩,rfl⟩
  rw [← eq,projected]
  have h := count (C.prod (B.comp π)) (ker π)
  have k := count C (ker π)
  have le : ker π ≤ ker (B.comp π) := fun x e => mem_ker.mpr (by simp [mem_ker.mp e])
  rw [ker_prod,← inf_assoc,inf_eq_left.mpr (inf_le_left.trans le)] at h
  omega

#print axioms consequence
#print axioms stacked
end
end Harborth.SplitAll.Projection
