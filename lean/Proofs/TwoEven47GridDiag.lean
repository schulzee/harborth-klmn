import TwoEven47GridCorrect
import TwoEven47MixExtend
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem conv_diag (hf : f ∈ specA D j) (hn : Normalized f P)
    (m : ℕ) (p : A a) (q t : A d) :
    conv (numerator P) m q p t p = correction P m q p t p := by
  have e (n : ℕ) : lead (atOrder P n) q p t p = edge P n q p t p := by
    apply CharTwo.add_eq_zero.mp
    rw [← edge_diag,last_zero hf hn,Polynomial.coeff_zero]
  induction m with
  | zero =>
    change coeffs (numerator P) 0 q p t p = _
    rw [num,correction,second_zero]
    simp only [xp,sr,Pi.add_apply,e,edge_zero,Pi.mul_apply,Pi.zero_apply,mul_zero,zero_add]
  | succ m ih =>
    have g : (V a d * conv (numerator P) m) q p t p =
        (V a d * (xp a d * second P m)) q p t p := by
      change V a d q p t p * conv (numerator P) m q p t p = _
      rw [ih];rfl
    rw [move] at g
    rw [conv_succ,num,correction,advance]
    change ((powT a d * lead (atOrder P (m+1))) + sr a d * Y a d j (atOrder P (m+1))) q p t p + (V a d * conv (numerator P) m) q p t p = _
    rw [g]
    simp only [Pi.add_apply,Pi.mul_apply,e,xp,sr]
    ring_nf
    simp [CharTwo.two_eq_zero]

open scoped Matrix
theorem interp_pow {k : Type} [Field k] {n : ℕ} {x : Fin n → k}
    (hx : Function.Injective x) (b : ℕ) :
    ∃ c : Fin n → k, ∀ i, ∑ r, c r * x i ^ r.val = x i ^ b := by
  let A := Matrix.vandermonde x
  let v := fun i => x i ^ b
  refine ⟨A⁻¹ *ᵥ v,fun i => ?_⟩
  have e : A *ᵥ (A⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)),Matrix.one_mulVec]
  simpa only [Matrix.mulVec,dotProduct,A,Matrix.vandermonde_apply,mul_comm,v] using congrFun e i

#print axioms conv_diag
end
end Harborth.TwoEven47.Positive
