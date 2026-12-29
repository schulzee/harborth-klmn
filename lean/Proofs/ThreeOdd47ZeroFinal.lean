import ThreeOdd47ZeroVanish
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
open LinearMap

def shiftA : ker (pairA G) →ₗ[K a b] Poly a b where
  toFun Q := mono 0 0 0 b * Q.val.val
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

def shiftB (H : ZeroTests G) : range (Qmap G H) →ₗ[K a b] Poly a b where
  toFun P := mono 0 0 a 0 * P.val
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

theorem mon_ne (i j s t : ℕ) : (mono i j s t : Poly a b) ≠ 0 := by
  rw [mono_eq]
  simp

theorem shiftA_inj : Function.Injective (shiftA G) := fun _ _ h =>
  Subtype.ext (Subtype.ext (mul_left_cancel₀ (mon_ne 0 0 0 b) h))

theorem shiftB_inj (H : ZeroTests G) : Function.Injective (shiftB G H) := fun _ _ h =>
  Subtype.ext (mul_left_cancel₀ (mon_ne 0 0 a 0) h)

private theorem finite_sub (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (h : FiniteDimensional k V) (U : Submodule k V) : Module.Finite k U := by infer_instance

set_option maxHeartbeats 900000 in
theorem zero_spaces_all (H : ZeroTests G) : ∃ A B, ZeroSpaces G A B := by
  have small : Module.Finite (K a b) (smallA a b) := finiteSmall a b
  have left : Module.Finite (K a b) (ker (pairA G)) := by
    exact (show ∀ U : Submodule (K a b) (smallA a b), Module.Finite (K a b) U from finite_sub _ _ (finiteSmall a b)) _
  refine ⟨range (shiftA G),range (shiftB G H),?_,inferInstance,inferInstance,?_,?_,?_,?_,?_⟩
  · rw [finrank_range_of_inj (shiftA_inj G),finrank_range_of_inj (shiftB_inj G H)]
    exact zero_count G H
  · rintro _ ⟨Q,rfl⟩
    exact span_mul (mono_mem (P:=fun i j s t => i=0 ∧ j=0 ∧ s=0 ∧ t=b)
      ⟨rfl,rfl,rfl,rfl⟩) Q.val.property (by intros; omega)
  · rintro _ ⟨⟨_,f,rfl⟩,rfl⟩
    exact span_mul (mono_mem (P:=fun i j s t => i=0 ∧ j=0 ∧ s=a ∧ t=0)
      ⟨rfl,rfl,rfl,rfl⟩) (qsmall G H f) (by intros; omega)
  · rintro _ ⟨Q,rfl⟩ _ h
    exact test_Q G Q h
  · rintro _ ⟨⟨_,f,rfl⟩,rfl⟩ _ h
    exact test_P G H f h
  · rintro _ ⟨Q,rfl⟩ _ ⟨⟨_,f,rfl⟩,rfl⟩
    exact exceptional G H Q f

theorem zero_spaces (_ha : 1 ≤ a) (_hb : 1 ≤ b) (H : ZeroTests G) :
    ∃ A B, ZeroSpaces G A B := zero_spaces_all G H

#print axioms zero_spaces_all
#print axioms zero_spaces
end
end Harborth.ThreeOdd47.Slot.Lim
