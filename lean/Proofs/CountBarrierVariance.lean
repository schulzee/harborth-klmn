import PositiveCount

/-! Card 224, Lemma 1. Signed integral form of the two variance bounds.
j is H-e and w gives the multiplicities of the degree increments. -/
namespace Harborth.EvenStage.Positive.CountBarrier
open Finset

theorem tangent (j δ : ℤ) :
    (4*δ+2)*max (j-δ) 0 ≤ j^2+j := by
  rcases le_total j δ with h|h
  · rw [max_eq_right (by omega : j-δ ≤ 0),mul_zero]
    rcases le_or_gt 0 j with b|b
    · nlinarith
    have : j ≤ -1 := by omega
    nlinarith
  rw [max_eq_left (by omega : 0 ≤ j-δ)]
  rcases le_or_gt j (2*δ) with b|b
  · nlinarith
  have : 2*δ+1 ≤ j := by omega
  nlinarith

theorem variance {ι : Type} (s : Finset ι) (j w : ι → ℤ) {r δ Δ : ℤ}
    (hr : 0 < r) (hw : ∀ i ∈ s, 0 ≤ w i)
    (mass : ∑ i ∈ s, w i = 2*r) (center : ∑ i ∈ s, j i*w i = 0)
    (spread : ∑ i ∈ s, (j i)^2*w i ≤ 2*Δ) :
    let k := ∑ i ∈ s, max (j i-δ) 0*w i
    k^2 + 2*δ*r*k ≤ r*Δ ∧ (2*δ+1)*k ≤ Δ := by
  let k := ∑ i ∈ s, max (j i-δ) 0*w i
  let u := k+δ*r
  have sq (i) (hi : i ∈ s) :
      4*r*u*(max (j i-δ) 0*w i) ≤
        r^2*((j i)^2*w i)+(2*r*u-2*r^2*δ)*(j i*w i)+(r*δ-u)^2*w i := by
    rcases le_total (j i) δ with h|h
    · rw [max_eq_right (by omega : j i-δ ≤ 0)]
      nlinarith only [mul_nonneg (sq_nonneg (r*(j i-δ)+u)) (hw i hi)]
    rw [max_eq_left (by omega : 0 ≤ j i-δ)]
    nlinarith only [mul_nonneg (sq_nonneg (r*(j i-δ)-u)) (hw i hi)]
  have b := sum_le_sum sq
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    mass,center] at b
  change k^2+2*δ*r*k ≤ r*Δ ∧ (2*δ+1)*k ≤ Δ
  constructor
  · apply le_of_mul_le_mul_left _ hr
    dsimp [u,k] at b ⊢
    nlinarith only [b,mul_le_mul_of_nonneg_left spread (sq_nonneg r)]
  · have h := sum_le_sum (s:=s) fun i hi =>
      mul_le_mul_of_nonneg_right (tangent (j i) δ) (hw i hi)
    simp only [mul_assoc,add_mul,sum_add_distrib,← mul_sum] at h
    unfold k
    linarith only [h,spread,center]

#print axioms variance
end Harborth.EvenStage.Positive.CountBarrier

