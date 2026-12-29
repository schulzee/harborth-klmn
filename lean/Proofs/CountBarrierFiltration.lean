import CountBarrierVariance

namespace Harborth.EvenStage.Positive.CountBarrier
open Finset

/-- Card 224, (3) to (4) to (2). I denotes the full double intersection sum.
The parameter k can be any nullity bounded by D(H-δ). -/
theorem filtration_bound {ι : Type} (s : Finset ι) (e w : ι → ℤ)
    {r H x I k δ : ℤ} (hr : 0 < r) (hd : 0 ≤ δ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 2*r)
    (first : ∑ i ∈ s, e i*w i = 2*H*r)
    (inter : I ≤ ∑ i ∈ s, e i*(2*H-e i)*w i)
    (cells : (2*H)^2*r-I-2*H*r ≤ 2*x)
    (hk : 0 ≤ k) (bound : k ≤ ∑ i ∈ s, max (H-e i-δ) 0*w i) :
    0 ≤ x-H*(H-1)*r ∧ k^2+2*δ*r*k ≤ r*(x-H*(H-1)*r) ∧
      (2*δ+1)*k ≤ x-H*(H-1)*r := by
  have center : ∑ i ∈ s, (H-e i)*w i = 0 := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,mass,first]
    ring
  have spread : ∑ i ∈ s, (H-e i)^2*w i ≤ 2*(x-H*(H-1)*r) := by
    have eq (i : ι) : (H-e i)^2*w i = H^2*w i - e i*(2*H-e i)*w i := by ring
    simp only [eq,sum_sub_distrib,← mul_sum,mass]
    linarith only [inter,cells]
  have hn := sum_nonneg (s:=s) (fun i hi => mul_nonneg (sq_nonneg (H-e i)) (hw i hi))
  obtain ⟨a,b⟩ := variance s (fun i => H-e i) w (δ:=δ) hr hw mass center spread
  exact ⟨by linarith only [hn,spread],
    le_trans (add_le_add (pow_le_pow_left₀ hk bound 2)
      (mul_le_mul_of_nonneg_left bound (by positivity))) a,
    le_trans (mul_le_mul_of_nonneg_left bound (by positivity)) b⟩

#print axioms filtration_bound
end Harborth.EvenStage.Positive.CountBarrier

