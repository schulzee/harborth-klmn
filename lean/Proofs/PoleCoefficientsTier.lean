import PoleCoefficientsMoments

/-! Extraction and interpolation of the highest row strip, six_openai §3, (11). -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a d L : ℕ}

def top (J : Coeff K a d 2) (u v y : K) : K :=
  ∑ z, J z * ((if z.val.1.2.val = a+1 then u ^ z.val.1.1.val * term z.val.2 v y else 0) -
    (if z.val.2.2.val = a+1 then u ^ z.val.2.1.val * term z.val.1 v y else 0))

lemma top_support (z : Atom a d 2) :
    (z.val.1.2.val = a+1 → 2 ≤ z.val.1.1.val ∧ z.val.2.1.val+4 ≤ d ∧ z.val.2.2.val+3 ≤ a) ∧
    (z.val.2.2.val = a+1 → 2 ≤ z.val.2.1.val ∧ z.val.1.1.val+4 ≤ d ∧ z.val.1.2.val+3 ≤ a) := by
  have h := z.property
  simp only [orig,caps] at h
  omega

lemma row_sum {x : Fin (2*a+1) → K} (hx : Function.Injective x) (ha : 2 ≤ a)
    (J : Coeff K a d 2) (u v y : K) :
    ∑ p, lagrangeWeight x p * x p ^ (a-2) * (x p-y) * eval J u (x p) v y = top J u v y := by
  have hit (e : Fin (a+2)) :
      ∑ p, lagrangeWeight x p * x p ^ (a-2) * (x p-y) * x p ^ e.val =
        if e.val = a+1 then 1 else 0 := by
    rw [difference_sum hx _ _ _ (by omega)]
    split_ifs <;> first | rfl | omega
  unfold eval top
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  let A := u ^ z.val.1.1.val * term z.val.2 v y
  let B := u ^ z.val.2.1.val * term z.val.1 v y
  trans J z * (A * (∑ p, lagrangeWeight x p * x p ^ (a-2) * (x p-y) * x p ^ z.val.1.2.val) -
    B * (∑ p, lagrangeWeight x p * x p ^ (a-2) * (x p-y) * x p ^ z.val.2.2.val))
  · rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
    apply sum_congr rfl
    intro p _
    unfold A B alt term
    ring
  · rw [hit,hit]
    unfold A B
    split_ifs <;> ring

lemma col_sum {u : Fin (2*d) → K} (hu : Function.Injective u)
    (J : Coeff K a d L) (s v y : K) {r : ℕ} (hr : r+L+2 ≤ d) :
    ∑ i, lagrangeWeight u i * u i ^ r * (u i-v) * eval J (u i) s v y = 0 := by
  have hit (f : Fin (d+L)) :
      ∑ i, lagrangeWeight u i * u i ^ r * (u i-v) * u i ^ f.val = 0 := by
    rw [difference_sum hu _ _ _ (by omega), if_neg (by omega)]
  unfold eval
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro z _
  let A := s ^ z.val.1.2.val * term z.val.2 v y
  let B := s ^ z.val.2.2.val * term z.val.1 v y
  trans J z * (A * (∑ i, lagrangeWeight u i * u i ^ r * (u i-v) * u i ^ z.val.1.1.val) -
    B * (∑ i, lagrangeWeight u i * u i ^ r * (u i-v) * u i ^ z.val.2.1.val))
  · rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    unfold A B alt term
    ring
  · rw [hit,hit]; ring

end
end Harborth.PoleCoefficients
