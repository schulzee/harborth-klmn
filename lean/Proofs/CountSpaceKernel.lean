import CountSpaceMap
import CountSpaceGraph
import CountSpaceMoment
import CountSpaceVariance

namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α]
variable {n : ℕ} (y : Fin n → K) (X : Fin n → (α → K) →ₗ[K] (α → K))

def left : (Sum α α → K[X]) →ₗ[K] (α → K[X]) where
  toFun p := p ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] in
theorem projection (hy : Function.Injective y) {q J h : ℕ} (hq : q ≤ h) (hj : n-J ≤ h) :
    (LinearMap.ker (moments y X q J)).map (box K α q).subtype ≤
      (space y (fun i => graph (X i)) h).map left := by
  rintro _ ⟨p,hp,rfl⟩
  have each (a : α) := (moment_iff_fin hy (fun i => X i (ev (y i) p.val) a) J).mp
    (fun t ht => congrFun (congrFun (LinearMap.mem_ker.mp hp) ⟨t,ht⟩) a)
  choose Q deg vals using each
  refine ⟨Sum.elim p.val Q,mem_space.mpr ⟨mem_box.mpr ?_,?_⟩,rfl⟩
  · rintro (a|a)
    · exact lt_of_lt_of_le (mem_box.mp p.property a) (by exact_mod_cast hq)
    exact lt_of_lt_of_le (deg a) (by exact_mod_cast hj)
  intro i
  rw [graph_mem]
  exact funext fun a => (vals a i).symm

theorem nullity_le (hy : Function.Injective y) {q J h : ℕ} (hq : q ≤ h) (hj : n-J ≤ h) :
    nullity y X q J ≤ D y (fun i => graph (X i)) h := by
  have cmp := Submodule.finrank_mono (projection y X hy hq hj)
  rw [Submodule.finrank_map_subtype_eq] at cmp
  unfold nullity D
  exact_mod_cast (cmp.trans (Submodule.finrank_map_le _ _))

#print axioms nullity_le
end
end Harborth.EvenStage.Positive.Filtration

