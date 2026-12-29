import TwoEven47HalfCalcAlgebra
import TwoEven47MaskRule
import TwoEven47EndDivisionSamples
import TwoEven47Derivative

/-! R95 Lemma 10.3. Both polynomials have coefficients in K a b, the rational field with both grid and auxiliary labels. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {J N : Poly a b}
set_option maxHeartbeats 700000

theorem half_calc (_ha : 2 ≤ a) (_hb : 2 ≤ b) {G : B1 a b} {J N : Poly a b}
    (alt : diag J = 0) (van : Vanish G J)
    (hJ : J ∈ span a b (fun x _ s _ => x+s+2 ≤ 2*a))
    (decomp : J = N + rev N)
    (hN : N ∈ span a b (fun x _ s _ => x+s+2 ≤ 2*a))
    (caps : xi * X 1 * J * N ∈ four a b (4*a-2) (4*b-2) (2*(a+b)-2) (2*(a+b)-2))
    (orth : M G (wz * J * N) = 0) :
    ∀ e ≤ a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
      col G (J * mono g y e h) = M G ((mono e y g h + mono g y e h) * J) := by
  have small : X 0 * X 3 * J * N ∈ span a b (fun x _ s _ => x+s+2 < 4*a) := by
    have t : (X 0 * X 3 : Poly a b) ∈ span a b (fun x _ s _ => x+s = 1) := by
      simpa [mono] using (mono_mem (a:=a) (b:=b) (P:=fun x _ s _ => x+s = 1)
        (x:=1) (y:=0) (s:=0) (t:=1) rfl)
    have tj : X 0 * X 3 * J ∈ span a b (fun x _ s _ => x+s+1 ≤ 2*a) :=
      span_mul t hJ (by intros; omega)
    exact span_mul tj hN (by intros; omega)
  have z : diag (X 0 * X 3 * J * N) = 0 := by
    unfold diag at alt ⊢
    rw [map_mul,map_mul,alt,mul_zero,zero_mul]
  rw [mul_add 2 a b] at caps
  exact derivative_eq ((half_col van decomp (Division.col_rev G small z).symm).trans
    (half_mask decomp orth (mask_all G caps)))

#print axioms half_calc

end
end Harborth.TwoEven47.Inject
