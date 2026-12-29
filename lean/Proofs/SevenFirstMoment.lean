import SevenFirstStrip
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.ResidueDouble
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}

open Polynomial in
lemma low_moment {x : Fin n → K} (hx : Function.Injective x) {F : K → K} {m : ℕ}
    (hf : Deg m F) (p : ℕ) (hp : p+m+2 ≤ n) :
    (∑ i, lagrangeWeight x i * x i^p * F (x i)) = 0 := by
  obtain ⟨f,hf,e⟩ := hf
  have h : (X^p * f).natDegree ≤ n-2 :=
    natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  simpa only [eval_mul,eval_pow,eval_X,e,mul_assoc] using sum_lagrange_eq_zero hx (by omega) h

variable (D : Data K 7 (2*d)) (C : Coeff K 3 d 2)

lemma row_moment (u v y : K) (k : ℕ) (hk : k ≤ 2) :
    (∑ a, lagrangeWeight D.x a * D.x a ^ k * eval C u (D.x a) v y) =
      if k = 2 then topH C u v else 0 := by
  have e := low_moment D.hx (strip_top C u v y) k (by omega)
  simp only [mul_sub,sum_sub_distrib,← mul_assoc] at e
  rw [sub_eq_zero.mp e,← sum_mul]
  simp_rw [mul_assoc,← pow_add]
  rw [power_sum D.hx _ (by omega)]
  split_ifs <;> first | omega | simp

def pTerm (z : Index d) (s v : K) :=
  if z.val.2.1.val = d ∧ z.val.2.2.val ≤ 3 then
    s ^ (z.val.2.2.val-1) * v ^ z.val.1.1.val else 0

def pStrip (s v : K) := ∑ z, C z * pTerm z s v
def extra (v : K) := ∑ z, C z *
  (if z.val.2.1.val = d ∧ z.val.2.2.val = 4 then v ^ z.val.1.1.val else 0)

lemma col_term (z : Index d) (p : ℕ) (hp : p < d) (s v y : K) :
    (∑ i, lagrangeWeight D.u i * D.u i ^ p * alt z (D.u i) s v y) =
    - (if p+1 = d then
      s * pTerm z s v + s^4 * (if z.val.2.1.val = d ∧ z.val.2.2.val = 4 then
        v ^ z.val.1.1.val else 0) else 0) := by
  have hz := support z
  have moment (f : ℕ) (hf : f ≤ d) (c : K) :
      (∑ i, lagrangeWeight D.u i * (D.u i ^ p * (D.u i ^ f * c))) =
      (if p+f+1 = 2*d then 1 else 0) * c := by
    rw [← power_sum D.hu (p+f) (by omega),sum_mul]
    simp only [pow_add,mul_assoc]
  simp only [alt,term,mul_sub,sum_sub_distrib,mul_assoc]
  rw [moment z.val.1.1.val (by omega),moment z.val.2.1.val (by omega),
    if_neg (show p+z.val.1.1.val+1 ≠ 2*d by omega),zero_mul,zero_sub,pTerm]
  split_ifs <;> first | omega | simp
  all_goals
    have hy : z.val.1.2.val = 0 := by omega
    simp only [hy,pow_zero,mul_one]
    first | rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)] |
      rw [show z.val.2.2.val = 4 by omega]

end
end Harborth.BasePaper.Spoke.Seven

