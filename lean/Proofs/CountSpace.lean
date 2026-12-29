import Mathlib

/-! Vector polynomials for card 224, section 2. Width h means degree < h. -/
namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module
variable {K ι α : Type} [Field K]
noncomputable section

def ev (z : K) : (α → K[X]) →ₗ[K] (α → K) where
  toFun p i := (p i).eval z
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem ev_apply (z : K) (p : α → K[X]) (i : α) : ev z p i = (p i).eval z := rfl

def box (K α : Type) [Field K] (h : ℕ) : Submodule K (α → K[X]) :=
  Submodule.pi Set.univ fun _ => degreeLT K h

@[simp] theorem mem_box {p : α → K[X]} {h : ℕ} :
    p ∈ box K α h ↔ ∀ i, (p i).degree < h := by
  simp [box,Submodule.mem_pi,mem_degreeLT]

def space (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ) :=
  box K α h ⊓ ⨅ i, (U i).comap (ev (y i))

@[simp] theorem mem_space {p : α → K[X]} {y : ι → K} {U : ι → Submodule K (α → K)} {h : ℕ} :
    p ∈ space y U h ↔ p ∈ box K α h ∧ ∀ i, ev (y i) p ∈ U i := by
  simp only [space,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]

def inside (W : Submodule K (α → K)) := ⨅ z : K, W.comap (ev z)
@[simp] theorem mem_inside {W : Submodule K (α → K)} {p : α → K[X]} :
    p ∈ inside W ↔ ∀ z, ev z p ∈ W := by
  simp only [inside,Submodule.mem_iInf,Submodule.mem_comap]

instance [Fintype α] (h : ℕ) : FiniteDimensional K (box K α h) := by
  let f : box K α h →ₗ[K] (α → degreeLT K h) :=
    { toFun := fun p i => ⟨p.val i,mem_degreeLT.mpr (mem_box.mp p.property i)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact FiniteDimensional.of_injective f fun p q e =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))

instance [Fintype α] (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ) :
    FiniteDimensional K (space y U h) :=
  FiniteDimensional.of_injective (Submodule.inclusion (show space y U h ≤ box K α h from inf_le_left))
    (Submodule.inclusion_injective _)

end
end Harborth.EvenStage.Positive.Filtration

