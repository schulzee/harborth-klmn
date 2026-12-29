import TwoEven47Derivative
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset MvPolynomial
open Harborth.Even47.Ordered (Acts differentiate diffTerm paired binary_square square_inj)
noncomputable section
variable {a b e g h y : ℕ} {G : B1 a b} {δ : K a b →+ K a b}
set_option maxHeartbeats 1200000


theorem derive_full_mask (act : Acts δ h y e g) (p r : A a) (q t : A b)
    (x z : K a b) (hz : z^2 = z) :
    δ (weight s p * weight u q * (weight s r * weight u t) * z *
      ((s p + s r) * (u q + u t) * x^2)) =
      (weight s p * weight u q * (weight s r * weight u t) * z *
        ((s p^e * s r^g + s p^g * s r^e) * (u q^h * u t^y + u q^y * u t^h) * x))^2 := by
  have k := congrArg₂ (· + ·) (derive_mask act p r q t x z hz) (derive_mask act p r t q x z hz)
  rw [←map_add,←CharTwo.add_sq] at k
  refine Eq.trans (congrArg δ ?_) (k.trans (congrArg (· ^ 2) ?_)) <;> ring

theorem derive_wz (act : Acts δ h y e g) (G : B1 a b) (f : Poly a b) :
    δ (M G (wz * f^2)) =
      (M G (((mono e 0 g 0 + mono g 0 e 0) * (mono 0 h 0 y + mono 0 y 0 h)) * f))^2 := by
  change δ (Positive.M G (tab _)) = (Positive.M G (tab _))^2
  simp only [Positive.M,LinearMap.coe_mk,AddHom.coe_mk,map_sum,CharTwo.sum_sq]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  simp [tab_apply,wz,mono,Positive.w]
  apply derive_full_mask act
  simp only [Positive.bit,CharTwo.add_sq,binary_square]

theorem derivative_diag {f : Poly a b}
    (hs : ∑ p, ∑ q, weight s p ^ 2 * weight u q ^ 2 * s p * u q * (tab f q p q p)^2 =
      M G (wz * f^2)) :
    ∀ e ≤ a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
    ∑ p, ∑ q, weight s p ^ 2 * weight u q ^ 2 * s p ^ (e+g) * u q ^ (h+y) * tab f q p q p =
      M G (((mono e 0 g 0 + mono g 0 e 0) * (mono 0 h 0 y + mono 0 y 0 h)) * f) := by
  intro e he g hg h hh y hy
  obtain ⟨δ,act⟩ := differentiate hh hy he hg
  apply square_inj
  rw [←derive_wz act,←hs]
  simp only [CharTwo.sum_sq,map_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  symm
  refine Eq.trans (congrArg δ ?_) ((act p p q q (tab f q p q p)).trans (congrArg (· ^ 2) ?_))
  · unfold diffTerm; ring
  unfold paired; rw [pow_add,pow_add];ring

#print axioms derivative_diag
end
end Harborth.TwoEven47.Inject
