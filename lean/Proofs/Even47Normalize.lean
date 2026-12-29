import Even47Field
import Even47Split

/-! The scalar extension, diagonal normalization and two reductions in §7.
Any finite linear system on the coefficient box can be supplied here. -/
namespace Harborth.Even47.Limits
open Harborth.SplitAll Harborth.EvenStage.OrderOne.Shift Module LinearMap Polynomial
noncomputable section
variable {I J k : Type} [Field k] [Fintype I] [Fintype J] {a d : ℕ}

def normalize (a d : ℕ) : Coeff (Fr k) I a d →ₗ[Fr k] Coeff (Fr k) I a d where
  toFun f i := inc (X : k[X]) ^ min i.2.val (a-1) * f i
  map_add' f g := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp [mul_left_comm]

omit [Fintype I] in
theorem normalize_injective : Function.Injective (normalize (k:=k) (I:=I) a d) := by
  have nz : inc (X : k[X]) ≠ 0 := (map_ne_zero_iff _ inc_inj).mpr X_ne_zero
  intro f g e
  funext i
  exact mul_left_cancel₀ (pow_ne_zero (min i.2.val (a-1)) nz) (congrFun e i)

def normalized (M : Matrix J (I × Fin (a+d)) (K a d)) :
    Submodule (Fr (K a d)) (Coeff (Fr (K a d)) I a d) :=
  (ker (M.map (Even47.extend a d)).mulVecLin).map (normalize a d)

set_option maxHeartbeats 1600000 in
theorem dimension (M : Matrix J (I × Fin (a+d)) (K a d)) :
    let S := Trace.red (normalized M)
    finrank (K a d) (S.map left) +
    finrank (K a d) ((S ⊓ ker left : Submodule (K a d) (Coeff (K a d) I a d)).map right) =
      finrank (K a d) (ker M.mulVecLin) := by
  dsimp only
  have h := Projection.count (normalize a d) (ker (M.map (Even47.extend a d)).mulVecLin)
  rw [ker_eq_bot.mpr normalize_injective, inf_bot_eq, finrank_bot, add_zero] at h
  rw [no_loss, normalized, h, extend_nullity]

#print axioms dimension
end
end Harborth.Even47.Limits
