import EvenScalarDimension
import DetectorGeneric
/-! #204, the extension of row brackets from the squares used in §8.
The weights are differentiated by the Vandermonde proof in DetectorDeriv. -/
namespace Harborth.EvenScalar
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n : ℕ} {w : Fin n → K}

theorem d_weight (hw : Function.Injective w) {a : ℕ} (ha : a ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagrangeWeight w i * w i ^ a) (i : Fin n) :
    D (lagrangeWeight w i) = (a:K) * lagrangeWeight w i ^ 2 * w i ^ (a-1) +
      (if a = n then 1 else 0 : K) * lagrangeWeight w i := by
  simpa only [lagWt_eq_lagrangeWeight] using weight_derivative hw ha D
    (by simpa only [lagWt_eq_lagrangeWeight] using act) i

omit [CharP K 2] in
theorem d_const (hw : Function.Injective w) (D : Derivation ℤ K K)
    (h : ∀ i, D (w i) = 0) (i : Fin n) : D (lagrangeWeight w i) = 0 := by
  have z (s : Finset (Fin n)) : D (∏ j ∈ s, (w i - w j)) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih => rw [Finset.prod_insert hk,D.leibniz,ih,map_sub,h,h]; simp
  have nz := lagrangeWeight_ne_zero hw i
  have eq := congrArg D (inv_mul_cancel₀ nz)
  have zi : D ((lagrangeWeight w i)⁻¹) = 0 := by
    rw [lagrangeWeight,inv_inv]
    exact z _
  rw [D.leibniz,zi,smul_eq_mul,smul_zero,add_zero,show D 1 = 0 by simp] at eq
  exact (mul_eq_zero.mp eq).resolve_left (inv_ne_zero nz)

theorem d_sq (D : Derivation ℤ K K) (x : K) : D (x^2) = 0 := by
  rw [sq,D.leibniz,CharTwo.add_self_eq_zero]

theorem d_even {a : ℕ} (hw : Function.Injective w) (ha : 2*a ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagrangeWeight w i * w i ^ (2*a))
    (i j : Fin n) (x : K) :
    D (lagrangeWeight w i * lagrangeWeight w j * w i * x^2) =
    lagrangeWeight w j * (lagrangeWeight w i * w i^a * x)^2 := by
  have dz (p : Fin n) : D (lagrangeWeight w p) =
      (if 2*a=n then 1 else 0 : K) * lagrangeWeight w p := by
    rw [d_weight hw ha D act,Nat.cast_mul, CharP.cast_eq_zero K 2,zero_mul,zero_mul,zero_mul,zero_add]
  have pair : D (lagrangeWeight w i * lagrangeWeight w j) = 0 := by
    rw [D.leibniz,dz,dz,smul_eq_mul,smul_eq_mul]
    rw [show lagrangeWeight w i * ((if 2*a=n then 1 else 0 : K) * lagrangeWeight w j) =
      lagrangeWeight w j * ((if 2*a=n then 1 else 0 : K) * lagrangeWeight w i) by ring,
      CharTwo.add_self_eq_zero]
  rw [D.leibniz,d_sq,D.leibniz,pair,act,mul_comm 2 a,pow_mul]
  simp only [smul_eq_mul]
  ring

theorem d_odd {b : ℕ} (hw : Function.Injective w) (hb : 2*b+1 < n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagrangeWeight w i * w i ^ (2*b+1))
    (j : Fin n) (x : K) :
    D (lagrangeWeight w j * x^2) = (lagrangeWeight w j * w j^b * x)^2 := by
  rw [D.leibniz,d_sq,d_weight hw hb.le D act,Nat.cast_add,Nat.cast_mul,
    CharP.cast_eq_zero K 2,Nat.cast_one,zero_mul,zero_add,Nat.add_sub_cancel,
    if_neg hb.ne,mul_comm 2 b, pow_mul]
  simp only [smul_eq_mul]
  ring

theorem d_both {a b : ℕ} (hw : Function.Injective w) (ha : 2*a ≤ n) (hb : 2*b+1 < n)
    (D E : Derivation ℤ K K) (ev : ∀ i, D (w i) = lagrangeWeight w i * w i ^ (2*a))
    (od : ∀ i, E (w i) = lagrangeWeight w i * w i ^ (2*b+1))
    (i j : Fin n) (x : K) :
    E (D (lagrangeWeight w i * lagrangeWeight w j * (w i + w j) * x^2)) =
    (lagrangeWeight w i * lagrangeWeight w j * x * (w i^a * w j^b + w i^b * w j^a))^2 := by
  rw [mul_add,add_mul,map_add,map_add,d_even hw ha D ev,mul_comm (lagrangeWeight w i)
    (lagrangeWeight w j),d_even hw ha D ev,d_odd hw hb E od,d_odd hw hb E od,
    ← CharTwo.add_sq]
  congr 1
  ring

#print axioms d_both
end
end Harborth.EvenScalar
