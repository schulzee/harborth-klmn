import CountSpaceKernel

/-! Card 224, Lemma 1. At the square width the graph constraint
determines the right component uniquely, and both projections agree. -/
namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module
noncomputable section
variable {K α : Type} [Field K] {n H : ℕ}
variable (y : Fin n → K) (X : Fin n → (α → K) →ₗ[K] (α → K))

theorem square_projection (hy : Function.Injective y) (hn : n = 2*H) :
    (LinearMap.ker (moments y X H H)).map (box K α H).subtype =
      (space y (fun i => graph (X i)) H).map left := by
  refine le_antisymm (projection y X hy le_rfl (by omega)) ?_
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨b,g⟩ := mem_space.mp hp
  let q : box K α H := ⟨left p,mem_box.mpr fun a => mem_box.mp b (.inl a)⟩
  refine ⟨q,LinearMap.mem_ker.mpr ?_,rfl⟩
  funext t a
  apply (moment_iff_fin hy (fun i => X i (ev (y i) q.val) a) H).mpr _ t.val t.isLt
  refine ⟨p (.inr a),?_,fun i => ?_⟩
  · rw [show n-H = H by omega]
    exact mem_box.mp b _
  exact (congrFun ((graph_mem _).mp (g i)) a).symm

theorem left_injective (hy : Function.Injective y) (le : H ≤ n) :
    Function.Injective (left.domRestrict (space y (fun i => graph (X i)) H)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p zero
  obtain ⟨b,g⟩ := mem_space.mp p.property
  apply Subtype.ext
  apply box_zero_of_le hy b (by simpa using le)
  intro i
  have z : ev (y i) p.val ∘ Sum.inl = 0 := by
    change ev (y i) (left p.val) = 0
    change left p.val = 0 at zero
    rw [zero,map_zero]
  have w := (graph_mem _).mp (g i)
  rw [z,map_zero] at w
  funext j
  cases j with
  | inl a => exact congrFun z a
  | inr a => exact congrFun w.symm a

theorem nullity_square [Fintype α] (hy : Function.Injective y) (hn : n = 2*H) :
    nullity y X H H = D y (fun i => graph (X i)) H := by
  have h := (LinearEquiv.ofInjective _ (left_injective y X hy (H:=H) (by omega))).finrank_eq
  rw [LinearMap.range_domRestrict,← square_projection y X hy hn,
    Submodule.finrank_map_subtype_eq] at h
  exact congrArg Int.ofNat h.symm

#print axioms square_projection
#print axioms left_injective
#print axioms nullity_square
end
end Harborth.EvenStage.Positive.Filtration
