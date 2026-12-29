import TenWeightPoly
import TenDefs
import PoleCoefficientsMoments

/-! §11, the two ordered row derivatives of the vertical side.
The first sends C_q(σ+s_q) to a square; the second kills that square. -/
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {p q : ℕ}
variable (D : Data K 9 10) (A : Axis D.x D.u p q)

lemma row_deriv (hp : p < 4) (a : Row) :
    A.D (lagrangeWeight D.x a * ((∑ i, D.x i) + D.x a)) =
      (lagrangeWeight D.x a * D.x a ^ p)^2 := by
  have zero : A.D (∑ i, D.x i) = 0 := by
    simp only [map_sum,A.even,lagWt_eq_lagrangeWeight]
    rw [power_sum D.hx _ (by omega),if_neg (by omega)]
  have w : A.D (lagrangeWeight D.x a) = 0 := by
    rw [EvenScalar.d_weight D.hx (show 2*p ≤ 9 by omega) A.D
      (by simpa only [lagWt_eq_lagrangeWeight] using A.even),if_neg (by omega),Nat.cast_mul,
      CharP.cast_eq_zero K 2]
    simp
  rw [A.D.leibniz,w,map_add,zero,A.even,lagWt_eq_lagrangeWeight,zero_add,smul_zero,add_zero,
    smul_eq_mul,mul_pow,← pow_mul,show p*2=2*p by omega]
  ring

omit [CharP K 2] in
lemma fixed_atom (T : Finset Col) (i j : Col) (b : Bool) (δ : Velocity K)
    (h : ∀ k, δ (D.u k) = 0) :
    δ (lagrangeWeight D.u i * lagrangeWeight D.u j * (if b then 1 else 0) *
      (weightPoly D.u T).eval (D.u j)) = 0 := by
  have bit : δ (if b then 1 else 0) = 0 := by cases b <;> simp
  simp only [δ.leibniz,weightPoly_const T j δ (h j) (fun k _ => h k),
    EvenScalar.d_const D.hu δ h,bit,smul_zero,add_zero]

lemma vertical_deriv (hp : p < 4) (r : Row) (T : Finset Col)
    (H : K → K → K → K) :
    A.E (A.D (VV D r (fun u v y =>
      (weightPoly D.u T).eval v * ((∑ i, D.x i) + y) * H u v y ^ 2))) = 0 := by
  simp only [VV,map_sum]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun a _ => ?_
  let c := lagrangeWeight D.u i * lagrangeWeight D.u j * (if vmask D r i j a then 1 else 0) *
    (weightPoly D.u T).eval (D.u j)
  let z := H (D.u i) (D.u j) (D.x a)
  have d : A.D c = 0 := fixed_atom D T i j _ A.D A.offD
  have e : A.E c = 0 := fixed_atom D T i j _ A.E A.offE
  rw [show lagrangeWeight D.u i * lagrangeWeight D.u j * lagrangeWeight D.x a *
      (if vmask D r i j a then 1 else 0) *
      ((weightPoly D.u T).eval (D.u j) * ((∑ i, D.x i) + D.x a) * z ^ 2) =
      c * (lagrangeWeight D.x a * ((∑ i, D.x i) + D.x a)) * z ^ 2 by unfold c; ring,
    A.D.leibniz,deriv_square,smul_zero,zero_add,A.D.leibniz,d,smul_zero,add_zero,
    row_deriv D A hp,smul_eq_mul,smul_eq_mul,A.E.leibniz,deriv_square,A.E.leibniz,
    e,deriv_square]
  simp

#print axioms row_deriv
#print axioms vertical_deriv
end
end Harborth.EvenStage.Ten
