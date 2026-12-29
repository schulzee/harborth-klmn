import Even47StageEnd
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

abbrev Grid3 (a d : ℕ) := A a → A d → A a → K a d
def ht (D : B1 a d) (V : Grid3 a d) (e g h : ℕ) := Limits.horizontal D
  fun r b t => (s r + s t) * V r b t * s r ^ e * u b ^ g * s t ^ h

open Harborth.EvenScalar in
theorem single_diff (hp : p ≤ a) (hq : q < a) (hg : g < d) :
    ∃ δ : K a d →+ K a d, ∀ r t b x,
      δ (weight s r * weight s t * s r * weight u b * x^2) =
      (paired s r t p q * weight u b * u b ^ g * x)^2 := by
  obtain ⟨X,hX,xs,xw⟩ := col_velocity a d (2*g+1)
  let emb : A a ↪ T a d ⊕ T a d := ⟨fun r => .inl (.inl r),by intro r t h; simpa using h⟩
  obtain ⟨A,hA,_⟩ := list_velocity emb (2*p)
  obtain ⟨B,hB,_⟩ := list_velocity emb (2*q+1)
  refine ⟨⟨⟨fun z => B (A (X z)),by simp⟩,by intros; simp⟩,?_⟩
  intro r t b x
  change B (A (X _)) = _
  rw [velocity_mul X,d_sq,mul_zero,zero_add,mul_comm (x^2),velocity_mul X,
    show X (weight s r * weight s t * s r) = 0 by simp [xs,xw],
    mul_zero,add_zero,odd_deriv u_injective hg X hX,mul_assoc,← mul_pow]
  rw [velocity_mul A,d_sq,mul_zero,zero_add,velocity_mul B,d_sq,mul_zero,add_zero,
    pair_deriv s_injective hp hq A B hA hB]
  unfold paired; ring

theorem enlarge_pair (hp : p ≤ a) (hq : q < a) (hg : g < d) (V : Grid3 a d)
    (z : Limits.horizontal D (fun r b t => (s r+s t)*V r b t^2) = 0) :
    Limits.horizontal D (fun r b t => V r b t * u b ^ g *
      (s r ^ p * s t ^ q + s r ^ q * s t ^ p)) = 0 := by
  obtain ⟨δ,hδ⟩ := single_diff hp hq hg
  apply sq_eq_zero_iff.mp
  refine Eq.trans ?_ ((congrArg δ z).trans (map_zero δ))
  simp only [Limits.horizontal,CharTwo.sum_sq,map_sum]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro b _
  let x := algebraMap F (K a d) (D.R (.inr (.inl r)) (.inl (t,b)))
  have hx : x^2 = x := binary_square _
  have eq := congrArg₂ (· + ·) (hδ r t b (x*V r b t)) (hδ t r b (x*V r b t))
  rw [← map_add,← CharTwo.add_sq] at eq
  symm
  refine Eq.trans (congrArg δ ?_) (eq.trans (congrArg (· ^ 2) ?_))
  · rw [mul_pow x,hx]; unfold x; ring
  · unfold x paired; ring

theorem enlarge_test (V : Grid3 a d) (he : e < a) (hq : q < a) (hg : g < d)
    (n l : ℕ) (z : ∀ b ∈ ({l,l+1} : Finset ℕ), Limits.horizontal D
      (fun r k t => (s r+s t)*(V r k t * u k ^ n * s t ^ b)^2) = 0) :
    ht D V e (g+n) (q+l) = 0 := by
  have L := enlarge_pair (by omega : e+1 ≤ a) hq hg _ (z l (by simp))
  have R := enlarge_pair he.le hq hg _ (z (l+1) (by simp))
  have H := congrArg₂ (· + ·) L R
  rw [add_zero] at H
  refine Eq.trans ?_ H
  simp only [ht,Limits.horizontal,← sum_add_distrib]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro k _
  simp only [pow_add,pow_one]
  ring_nf
  have hz : (2 : K a d) = 0 := by simpa using (CharP.cast_eq_zero (K a d) 2)
  simp [hz]

#print axioms enlarge_test
end
end Harborth.Even47.Ordered
