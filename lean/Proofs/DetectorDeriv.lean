import Detector
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Vandermonde

/- The degree range used in the extended derivation theorem. The proof uses
differentiated Lagrange moments instead of differentiating inverse products. -/
namespace Harborth.Paper2
open Polynomial Harborth.Paper1
variable {K : Type} [Field K] [CharP K 2] {n a : ℕ} {w : Fin n → K}

omit [CharP K 2] in
private lemma moments (hw : Function.Injective w) {j : ℕ} (hj : j < n) :
    (∑ i, lagWt w i * w i ^ j) = if j+1 = n then 1 else 0 := by
  split
  · have eq := coeff_top_eq_sum_lagrange hw (by omega) (P := X ^ j)
      (by rw [natDegree_X_pow]; omega)
    simpa [coeff_X_pow,show n-1 = j by omega,lagWt_eq_lagrangeWeight] using eq.symm
  · exact lagWt_sum_pow_zero hw (by rw [Fintype.card_fin]; omega)

private lemma double_moment (hw : Function.Injective w) (ha : a ≤ n) {j : ℕ} (hj : j < n) :
    (∑ i, (↑(a+j) : K) * lagWt w i ^ 2 * w i ^ (a+j-1)) =
      (if a = n then 1 else 0 : K) * (∑ i, lagWt w i * w i ^ j) := by
  rw [moments hw hj]
  rcases Nat.even_or_odd (a+j) with ⟨k,hk⟩|⟨k,hk⟩
  · have : (↑(a+j) : K) = 0 := by rw [hk,Nat.cast_add,char2_add_self]
    rw [this]
    split_ifs <;> first | omega | simp
  · have : (↑(a+j) : K) = 1 := by
      rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,show (2:K) = 0 from by
        simpa using CharP.cast_eq_zero K 2,zero_mul,zero_add]
    rw [this, show a+j-1 = k*2 by omega]
    simp only [one_mul,pow_mul,← mul_pow,← CharTwo.sum_sq]
    rw [moments hw (by omega : k < n)]
    split_ifs <;> first | omega | simp

theorem weight_derivative (hw : Function.Injective w) (ha : a ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagWt w i * w i ^ a) (i : Fin n) :
    D (lagWt w i) = (a:K) * lagWt w i ^ 2 * w i ^ (a-1) +
      (if a = n then 1 else 0 : K) * lagWt w i := by
  let err := fun p => D (lagWt w p) - ((a:K) * lagWt w p ^ 2 * w p ^ (a-1) +
      (if a = n then 1 else 0 : K) * lagWt w p)
  suffices err = 0 from sub_eq_zero.mp (congrFun this i)
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hw
  intro j
  have diff : ∑ p, D (lagWt w p * w p ^ j.val) = 0 := by
    rw [← map_sum, moments hw j.isLt]
    split <;> simp
  have dm := double_moment hw ha j.isLt
  have term (p : Fin n) :
      err p * w p ^ j.val =
        D (lagWt w p * w p ^ j.val) +
        ↑(a+j.val) * lagWt w p ^ 2 * w p ^ (a+j.val-1) -
        (if a = n then 1 else 0 : K) * (lagWt w p * w p ^ j.val) := by
    simp only [err,D.leibniz,D.leibniz_pow,act,smul_eq_mul,nsmul_eq_mul,Nat.cast_add]
    by_cases za : a = 0
    · rw [za,Nat.cast_zero,pow_zero,zero_add,zero_add]
      ring_nf
      simp only [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2, mul_zero,add_zero]
    by_cases zj : j.val = 0
    · rw [zj,Nat.cast_zero,pow_zero,add_zero,add_zero]
      simp only [char2_sub_eq_add]
      ring
    rw [show a+j.val-1 = a-1+j.val by omega,pow_add]
    have ex : w p ^ (a-1) * w p ^ j.val = w p ^ a * w p ^ (j.val-1) := by
      rw [←pow_add,←pow_add,show a-1+j.val=a+(j.val-1) by omega]
    rw [ex]
    simp only [char2_sub_eq_add]
    ring_nf
    simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]
    rw [mul_assoc _ (w p ^ (a-1)),ex]; ring
  simp_rw [term,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [diff,zero_add,dm,Finset.mul_sum,sub_self]

#print axioms weight_derivative

private lemma sq_zero (D : Derivation ℤ K K) (x : K) : D (x^2) = 0 := by
  rw [sq,D.leibniz,char2_add_self]

private lemma first_diff (hw : Function.Injective w) (ha : 2*a ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagWt w i * w i ^ (2*a))
    (i j : Fin n) (x : K) :
    D (lagWt w i * lagWt w j * w i * x^2) =
    lagWt w j * (lagWt w i * w i^a * x)^2 := by
  have dz (p : Fin n) : D (lagWt w p) = (if 2*a=n then 1 else 0 : K) * lagWt w p := by
    rw [weight_derivative hw ha D act,Nat.cast_mul, CharP.cast_eq_zero K 2,zero_mul,zero_mul,zero_mul,zero_add]
  have pair : D (lagWt w i * lagWt w j) = 0 := by
    rw [D.leibniz,dz,dz,smul_eq_mul,smul_eq_mul]
    rw [show lagWt w i * ((if 2*a=n then 1 else 0 : K) * lagWt w j) =
      lagWt w j * ((if 2*a=n then 1 else 0 : K) * lagWt w i) by ring,char2_add_self]
  rw [D.leibniz,sq_zero,D.leibniz,pair,act,mul_comm 2 a,pow_mul]
  simp only [smul_eq_mul]
  ring

private lemma second_diff {b : ℕ} (hw : Function.Injective w) (hb : 2*b+1 ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagWt w i * w i ^ (2*b+1))
    (j : Fin n) (x : K) :
    D (lagWt w j * x^2) + (if 2*b+1=n then 1 else 0 : K) * (lagWt w j * x^2) =
    (lagWt w j * w j^b * x)^2 := by
  rw [D.leibniz,sq_zero,weight_derivative hw hb D act,Nat.cast_add,Nat.cast_mul,
    CharP.cast_eq_zero K 2,Nat.cast_one,zero_mul,zero_add,Nat.add_sub_cancel,
    mul_comm 2 b, pow_mul]
  simp only [smul_eq_mul]
  ring_nf
  simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]

/-- Ordered sum. S need not be a polynomial; it can be any table of evaluated
    values. The factor L is binary and hence idempotent. -/
noncomputable def phiTable (L : Tournament (Fin n)) (w : Fin n → K) (S : Fin n → Fin n → K) :=
  ∑ i, ∑ j, tourEntry (K := K) (L.adj i j) * lagWt w i * lagWt w j * w i *
    (w i + w j)^2 * S i j ^ 2

/-- The two endpoint identities of the extended derivation theorem in one.
The correction is zero at even n and is the identity when 2b+1=n. -/
theorem extended_test {b : ℕ} (hw : Function.Injective w) (ha : 2*a ≤ n) (hb : 2*b+1 ≤ n)
    (D E : Derivation ℤ K K)
    (even : ∀ i, D (w i) = lagWt w i * w i ^ (2*a))
    (odd : ∀ i, E (w i) = lagWt w i * w i ^ (2*b+1))
    (L : Tournament (Fin n)) (S : Fin n → Fin n → K) :
    E (D (phiTable L w S)) + (if 2*b+1=n then 1 else 0 : K) * D (phiTable L w S) =
    (∑ i, ∑ j, tourEntry (K := K) (L.adj i j) * lagWt w i * lagWt w j *
      (w i + w j) * S i j * (w j ^ b * w i ^ a)) ^ 2 := by
  unfold phiTable
  simp only [map_sum,Finset.mul_sum,← Finset.sum_add_distrib,CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have bit : (tourEntry (K := K) (L.adj i j))^2 = tourEntry (K := K) (L.adj i j) := by
    unfold tourEntry; split <;> simp
  let x := tourEntry (K := K) (L.adj i j) * (w i + w j) * S i j
  have expand : tourEntry (K := K) (L.adj i j) * lagWt w i * lagWt w j * w i *
      (w i + w j)^2 * S i j ^ 2 = lagWt w i * lagWt w j * w i * x^2 := by
    unfold x; rw [mul_pow,mul_pow,bit]; ring
  rw [expand, first_diff hw ha D even, second_diff hw hb E odd]
  unfold x; ring

#print axioms extended_test
end Harborth.Paper2
