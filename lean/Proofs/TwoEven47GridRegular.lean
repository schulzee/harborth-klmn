import TwoEven47GridTestsA
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def regular (D : B1 a d) (j : ℕ) : Submodule (K a d) (Coeff a d j) where
  carrier := {P | ∃ f ∈ specA D j, Normalized f P}
  zero_mem' := ⟨0,Submodule.zero_mem _,by intro i; simp⟩
  add_mem' := by
    rintro P Q ⟨f,hf,hp⟩ ⟨g,hg,hq⟩
    refine ⟨f+g,Submodule.add_mem _ hf hg,fun i => ?_⟩
    simp only [Pi.add_apply,map_add,hp i,hq i,mul_add]
  smul_mem' := by
    rintro c P ⟨f,hf,hp⟩
    refine ⟨emb a d c • f,Submodule.smul_mem _ _ hf,fun i => ?_⟩
    simp only [Pi.smul_apply,Polynomial.smul_eq_C_mul,map_mul,inc_emb,hp i,smul_eq_mul]
    ring

def reduceReg (D : B1 a d) (j : ℕ) : ↥(regular D j) →ₗ[K a d] ↥(limA D j) where
  toFun x := ⟨atOrder x.val 0,by
    obtain ⟨f,hf,hp⟩ := x.property
    exact ⟨x.val,⟨f,hf,funext fun i => (hp i).symm⟩,fun i => rfl⟩⟩
  map_add' := by
    intros; apply Subtype.ext;funext i;simp [atOrder]
  map_smul' := by
    intros; apply Subtype.ext;funext i;simp [atOrder]

theorem section_exists (D : B1 a d) (j : ℕ) :
    ∃ S : ↥(limA D j) →ₗ[K a d] ↥(regular D j), ∀ x, atOrder (S x).val 0 = x.val := by
  have h : Function.Surjective (reduceReg D j) := by
    intro v
    obtain ⟨g,⟨f,hf,eq⟩,c⟩ := v.property
    exact ⟨⟨g,f,hf,fun i => (congrFun eq i).symm⟩,Subtype.ext (funext c)⟩
  obtain ⟨S,hS⟩ := (reduceReg D j).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  exact ⟨S,fun x => congrArg Subtype.val (DFunLike.congr_fun hS x)⟩

#print axioms section_exists
end
end Harborth.TwoEven47.Positive
