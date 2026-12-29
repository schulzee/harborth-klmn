import TwoEven47MaskCol
import Even47KeysDiff

/-! R95 §§8–11, derivation and square root on both even lists. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset MvPolynomial
open Harborth.Even47.Ordered (Acts differentiate diffTerm paired binary_square square_inj)
noncomputable section
variable {a b e g h y : ℕ} {G : B1 a b} {δ : K a b →+ K a b}
set_option maxHeartbeats 1200000

theorem derive_mask (act : Acts δ h y e g) (p r : A a) (q t : A b)
    (x z : K a b) (hz : z^2 = z) :
    δ (weight s p * weight u q * (weight s r * weight u t) * z *
      ((s p + s r) * u t * x^2)) =
      (weight s p * weight u q * (weight s r * weight u t) * z *
        ((s p^e * u q^y * s r^g * u t^h + s p^g * u q^y * s r^e * u t^h) * x))^2 := by
  have k := congrArg₂ (· + ·) (act p r t q (z*x)) (act r p t q (z*x))
  rw [←map_add,←CharTwo.add_sq] at k
  refine Eq.trans (congrArg δ ?_) (k.trans (congrArg (· ^ 2) ?_))
  · unfold diffTerm; rw [mul_pow,hz];ring
  unfold paired;ring

theorem derive_M (act : Acts δ h y e g) (G : B1 a b) (f : Poly a b) :
    δ (M G (xi * X 3 * f^2)) =
      (M G ((mono e y g h + mono g y e h) * f))^2 := by
  change δ (Positive.M G (tab _)) = (Positive.M G (tab _))^2
  simp only [Positive.M,LinearMap.coe_mk,AddHom.coe_mk,map_sum,CharTwo.sum_sq]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  simp [tab_apply,xi,mono,Positive.w]
  apply derive_mask act
  simp only [Positive.bit,CharTwo.add_sq,binary_square]

theorem derive_col (act : Acts δ h y e g) (G : B1 a b) (f : Poly a b) :
    δ (col G (mono 0 1 1 0 * f^2)) = (col G (f * mono g y e h))^2 := by
  simp only [col_apply,mul_sum,map_sum,CharTwo.sum_sq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  let z := Path.entry (k:=K a b) G p i r i
  have hz : z^2=z := binary_square _
  refine Eq.trans (congrArg δ ?_) ((act r p i i (z * tab f i p i r)).trans (congrArg (· ^ 2) ?_))
  · unfold diffTerm
    rw [mul_pow,hz]
    simp [z,tab_apply,mono];ring
  unfold paired
  simp [z,tab_apply,mono];ring

theorem derivative {f : Poly a b} (hs : M G (xi * X 3 * f^2) = 0) :
    ∀ e ≤ a, ∀ g < a, ∀ h ≤ b, ∀ y < b, M G ((mono e y g h + mono g y e h) * f) = 0 := by
  intro e he g hg h hh y hy
  obtain ⟨δ,act⟩ := differentiate hh hy he hg
  apply sq_eq_zero_iff.mp
  rw [←derive_M act,hs,map_zero]

theorem derivative_eq {f g : Poly a b}
    (hs : col G (mono 0 1 1 0 * f^2) = M G (xi * X 3 * g^2)) :
    ∀ e ≤ a, ∀ k < a, ∀ h ≤ b, ∀ y < b,
      col G (f * mono k y e h) = M G ((mono e y k h + mono k y e h) * g) := by
  intro e he k hg h hh y hy
  obtain ⟨δ,act⟩ := differentiate hh hy he hg
  apply square_inj
  rw [←derive_col act,←derive_M act,hs]

#print axioms derivative
#print axioms derivative_eq
end
end Harborth.TwoEven47.Inject
