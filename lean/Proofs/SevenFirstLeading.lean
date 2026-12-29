import SevenFirstMoment
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.ResidueDouble
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}

variable [CharP K 2]
variable (D : Data K 7 (2*d)) (C : Coeff K 3 d 2)

lemma col_raw (p : ℕ) (hp : p < d) (s v y : K) :
    (∑ i, lagrangeWeight D.u i * D.u i ^ p * eval C (D.u i) s v y) =
      if p+1 = d then s * pStrip C s v + s^4 * extra C v else 0 := by
  simp only [eval,mul_sum]
  rw [sum_comm]
  simp only [pStrip,extra,mul_sum,← sum_add_distrib]
  have eq (z : Index d) :
      (∑ i, lagrangeWeight D.u i * D.u i ^ p * (C z * alt z (D.u i) s v y)) =
      C z * (∑ i, lagrangeWeight D.u i * D.u i ^ p * alt z (D.u i) s v y) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp_rw [eq,col_term D _ p hp,CharTwo.neg_eq]
  split
  · refine sum_congr rfl fun z _ => ?_
    ring
  · simp

omit [CharP K 2] in
lemma row_pStrip (v : K) :
    (∑ a, lagrangeWeight D.x a * D.x a ^ 2 * (D.x a * pStrip C (D.x a) v)) = 0 := by
  simp only [pStrip,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun z _ => ?_
  unfold pTerm
  split
  · rw [← mul_zero (C z * v ^ z.val.1.1.val),
      ← show (∑ a, lagrangeWeight D.x a * D.x a ^ (3+(z.val.2.2.val-1))) = 0 by
        rw [power_sum D.hx _ (by omega),if_neg (by omega)],mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [pow_add]; ring
  · simp

include D in
lemma extra_zero (hd : 5 ≤ d) (deg : ∀ v, Deg (d-3) (fun u => topH C u v)) (v : K) :
    extra C v = 0 := by
  have h := low_moment D.hu (deg v) (d-1) (by omega)
  have eq (i) : topH C (D.u i) v =
      ∑ a, lagrangeWeight D.x a * D.x a ^ 2 * eval C (D.u i) (D.x a) v 0 :=
    (row_moment D C _ _ 0 2 (by decide)).symm
  simp_rw [eq,mul_sum] at h
  rw [sum_comm] at h
  have e (a) : (∑ i, lagrangeWeight D.u i * D.u i ^ (d-1) *
      (lagrangeWeight D.x a * D.x a ^ 2 * eval C (D.u i) (D.x a) v 0)) =
      lagrangeWeight D.x a * D.x a ^ 2 * (D.x a * pStrip C (D.x a) v + D.x a ^ 4 * extra C v) := by
    have e0 := col_raw D C (d-1) (by omega) (D.x a) v 0
    rw [if_pos (by omega)] at e0
    rw [← e0,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [e,mul_add,sum_add_distrib,row_pStrip,zero_add] at h
  simp only [← mul_assoc,← sum_mul] at h
  have f : (∑ a, lagrangeWeight D.x a * D.x a ^ 2 * D.x a ^ 4) = 1 := by
    simp_rw [mul_assoc,← pow_add]; exact power_sum D.hx 6 (by decide)
  rwa [f,one_mul] at h

lemma col_moment (hd : 5 ≤ d) (deg : ∀ v, Deg (d-3) (fun u => topH C u v))
    (p : ℕ) (hp : p < d) (s v y : K) :
    (∑ i, lagrangeWeight D.u i * D.u i ^ p * eval C (D.u i) s v y) =
      if p+1 = d then s * pStrip C s v else 0 := by
  rw [col_raw D C p hp,extra_zero D C hd deg,mul_zero,add_zero]

end
end Harborth.BasePaper.Spoke.Seven

