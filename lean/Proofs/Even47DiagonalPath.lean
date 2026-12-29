import Even47Orthogonal

namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d} {ha : 0 < a}

def wu (a d : ℕ) : Slot a d := fun i p _ r => (s p+s r)*u i

theorem wu_split (D : B1 a d) (hv : J ∈ spanOf (safe a d)) (hw : L ∈ spanOf (safe a d)) :
    R D (wu a d * J * L) = H D (wu a d * J * L) + H D (rev (wu a d * J * L)) := by
  let B := R D - (H D + (H D).comp (flipMap a d))
  have base (e f : Powers) (he : safe a d e) (hf : safe a d f) :
      B (wu a d * mono e * mono f) = 0 := by
    have h : wu a d * mono e * mono f = mono (shiftP e f 1 0) + mono (shiftP e f 1 1) := by
      funext i p q r
      simp only [wu,Pi.mul_apply,Pi.add_apply,mono,shiftP,pow_add,Nat.sub_zero,
        Nat.sub_self,pow_zero,pow_one]
      ring
    have t (j : ℕ) (hj : j ≤ 1) : B (mono (shiftP e f 1 j)) = 0 := by
      apply sub_eq_zero.mpr
      apply mon_split
      apply threshold <;> unfold safe at he hf <;> simp only [shiftP] <;> omega
    rw [h,map_add,t 0 (by decide),t 1 (by decide),add_zero]
  apply sub_eq_zero.mp
  change B (wu a d * J * L) = 0
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨e,he,rfl⟩ := h
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨f,hf,rfl⟩ := h
      exact base e f he hf
    | zero => simp
    | add x y _ _ h g => rw [mul_add,map_add,h,g,add_zero]
    | smul c x _ h => rw [mul_smul_comm,map_smul,h,smul_zero]
  | zero => simp
  | add x y _ _ h g => rw [mul_add,add_mul,map_add,h,g,add_zero]
  | smul c x _ h => rw [mul_smul_comm,smul_mul_assoc,map_smul,h,smul_zero]


theorem diagonal_path (aa : 2 ≤ a) (dd : 2 ≤ d) (h : J ∈ W D ha) (sym : rev J = J) :
    R D (wu a d * J * J) = 0 := by
  rw [wu_split D (safe_W h) (safe_W h),← map_add]
  have e : wu a d * J * J + rev (wu a d * J * J) = wz a d * J * J := by
    have t : rev (wu a d * J * J) = rev (wu a d) * rev J * rev J := rfl
    rw [t,sym]
    funext i p q r
    simp only [Pi.mul_apply,Pi.add_apply,wu,wz,rev]; ring
  rw [e,products aa dd h h]

#print axioms diagonal_path
end
end Harborth.Even47.Ordered
