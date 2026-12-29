import TwoEven47GridMask
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

set_option maxHeartbeats 1200000

theorem half_mask (D : B1 a d) (h : J ∈ spanOf (support a d)) :
    R D (wu a d * J * rev J) = target D (wz a d * J * rev J) := by
  have z : defect D (wu a d * J * rev J) = 0 := by
    refine test (wu a d) (defect D) ?_ h h
    intro e he f hf
    have m : wu a d * mono e * rev (mono f) =
        mono (shiftP e f.flip 1 0) + mono (shiftP e f.flip 1 1) := by
      rw [rev_mono]
      funext i p q r
      simp only [wu,Pi.mul_apply,Pi.add_apply,mono,shiftP,pow_add,Nat.sub_zero,
        Nat.sub_self,pow_zero,pow_one]
      ring
    rw [m,map_add,shift_zero D he hf 1 0 (by decide) (by decide),
      shift_zero D he hf 1 1 (by decide) (by decide),add_zero]
  rw [defect,LinearMap.sub_apply,sub_eq_zero,LinearMap.add_apply] at z
  rw [z]
  change H D _ + H D (rev (wu a d * J * rev J)) = H D (rev (wz a d * J * rev J))
  rw [← map_add]
  congr 1
  funext i p q r
  simp only [wu,wz,rev,Pi.add_apply,Pi.mul_apply]
  ring

#print axioms half_mask
end
end Harborth.TwoEven47.Grid
