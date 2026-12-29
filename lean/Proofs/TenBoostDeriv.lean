import EvenScalarDeriv
import SevenTraceDefs

/-! §10. A derivative on the third coordinate replaces its weight by
a square. At the endpoint we retain the correction term explicitly. -/
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenScalar
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n m j c k l : ℕ}
    {x : Fin n → K} {z : Fin m → K}

lemma third_d (hz : Function.Injective z) (hc : c ≤ 1) (hj : 2*j+1 ≤ m+c)
    (D : Velocity K) (hd : ∀ a, D (z a) = lagrangeWeight z a * z a ^ (2*j+1-c))
    (a : Fin m) :
    D (lagrangeWeight z a * z a ^ c) = (lagrangeWeight z a * z a ^ j)^2 +
      (if 2*j+1-c=m then 1 else 0 : K) * (lagrangeWeight z a * z a ^ c) := by
  interval_cases c
  · simp only [Nat.sub_zero,pow_zero,mul_one] at hd ⊢
    rw [d_weight hz (by omega) D hd,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K 2,
      Nat.cast_one,zero_mul,zero_add,one_mul,Nat.add_sub_cancel,mul_comm 2 j,pow_mul,mul_pow]
  simp only [Nat.add_sub_cancel,pow_one] at hd ⊢
  rw [D.leibniz,d_weight hz (by omega) D hd,hd,Nat.cast_mul,CharP.cast_eq_zero K 2]
  simp only [zero_mul,zero_add,smul_eq_mul]
  ring

def base (x : Fin n → K) (i r : Fin n) :=
  lagrangeWeight x i * lagrangeWeight x r * (x i + x r)

def boostTerm (x : Fin n → K) (z : Fin m → K) (c : ℕ) (i r : Fin n) (a : Fin m) (w : K) :=
  base x i r * (lagrangeWeight z a * z a ^ c) * w ^ 2

lemma third_term (hx : Function.Injective x) (hz : Function.Injective z)
    (hc : c ≤ 1) (hj : 2*j+1 ≤ m+c) (D : Velocity K)
    (hd : ∀ a, D (z a) = lagrangeWeight z a * z a ^ (2*j+1-c))
    (hdx : ∀ i, D (x i) = 0) (i r : Fin n) (a : Fin m) (w : K) :
    D (boostTerm x z c i r a w) =
      base x i r * (lagrangeWeight z a * z a ^ j * w)^2 +
      (if 2*j+1-c=m then 1 else 0 : K) * boostTerm x z c i r a w := by
  have db : D (base x i r) = 0 := by
    rw [base,D.leibniz,D.leibniz,d_const hx D hdx,d_const hx D hdx,map_add,hdx,hdx]
    simp
  rw [boostTerm,D.leibniz,d_sq,D.leibniz,db,third_d hz hc hj D hd]
  simp only [smul_eq_mul]
  ring

lemma third_sum (hx : Function.Injective x) (hz : Function.Injective z)
    (hc : c ≤ 1) (hj : 2*j+1 ≤ m+c) (D : Velocity K)
    (hd : ∀ a, D (z a) = lagrangeWeight z a * z a ^ (2*j+1-c))
    (hdx : ∀ i, D (x i) = 0) (w : Fin n → Fin n → Fin m → K)
    (h : ∑ i, ∑ r, ∑ a, boostTerm x z c i r a (w i r a) = 0) :
    ∑ i, ∑ r, ∑ a, base x i r * (lagrangeWeight z a * z a ^ j * w i r a)^2 = 0 := by
  have e := congrArg D h
  simp only [map_sum,map_zero,third_term hx hz hc hj D hd hdx,Finset.sum_add_distrib] at e
  simp only [← Finset.mul_sum,h,mul_zero,add_zero] at e
  simpa only [Finset.mul_sum] using e

lemma boost_d (hx : Function.Injective x) (hk : 2*k ≤ n) (hl : 2*l+1 < n)
    (D E : Velocity K) (ev : ∀ i, D (x i) = lagrangeWeight x i * x i ^ (2*k))
    (od : ∀ i, E (x i) = lagrangeWeight x i * x i ^ (2*l+1))
    (w : Fin n → Fin n → Fin m → K)
    (h : ∑ i, ∑ r, ∑ a, base x i r * (w i r a)^2 = 0) :
    ∑ i, ∑ r, ∑ a, lagrangeWeight x i * lagrangeWeight x r * w i r a *
      (x i ^ k * x r ^ l + x i ^ l * x r ^ k) = 0 := by
  have e := congrArg E (congrArg D h)
  simp only [base,map_sum,map_zero,d_both hx hk hl D E ev od,← CharTwo.sum_sq] at e
  exact sq_eq_zero_iff.mp e

#print axioms third_sum
#print axioms boost_d
end
end Harborth.EvenStage.Ten
