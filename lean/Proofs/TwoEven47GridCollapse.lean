import TwoEven47GridSpecialWeights
namespace Harborth.TwoEven47.Rational
open Even47 Finset Even47.Limits
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

variable {Z : Type} [Field Z] [CharP Z 2] (Y : A b → Z)
omit [CharP Z 2] in
lemma pow_left (τ X : Z) (nz : τ ≠ 0) (nx : X ≠ 0)
    (s t k h l : ℕ) (e : s+b-1 = t+k) (lt : l ≤ b) (hb : 0 < b) :
    (τ*X)^(2*b-1) * ((τ*X)⁻¹)^(t+l) * τ^s * X^(s+h) =
    (τ⁻¹)^h * (τ*X)^k * (τ*X)^(b+h-l) := by
  simp only [inv_pow,mul_pow]
  field_simp
  calc
    _ = τ^(2*b-1+s+h) * X^(2*b-1+s+h) := by simp only [pow_add];ring
    _ = τ^(t+l+k+(b+h-l)) * X^(t+l+k+(b+h-l)) := by
      rw [show 2*b-1+s+h=t+l+k+(b+h-l) by omega]
    _ = _ := by simp only [pow_add];ring

omit [CharP Z 2] in
lemma pow_right (ha : 0 < a) (τ Y : Z) (nz : τ ≠ 0) (ny : Y ≠ 0)
    (s t k h l : ℕ) (e : s+b-1 = t+k) (lt : l ≤ b) (hb : 0 < b) :
    (τ*Y)^(2*a-1) * ((τ*Y)⁻¹)^(s+h) * τ^s * Y^(t+l) =
    τ^(2*a-1) * (τ⁻¹)^h * Y^(2*a+2*b-2) * (Y⁻¹)^k * (Y⁻¹)^(b+h-l) := by
  simp only [inv_pow,mul_pow]
  field_simp
  calc
    _ = τ^(s+h) * Y^(2*a-1+(t+l)+k+(b+h-l)) := by simp only [pow_add];ring
    _ = τ^(s+h) * Y^(s+h+(2*a+2*b-2)) := by
      rw [show 2*a-1+(t+l)+k+(b+h-l)=s+h+(2*a+2*b-2) by omega]
    _ = _ := by simp only [pow_add];ring

theorem collapse (X : A a → Z) (τ : Z) (C : T a b → Z) (hx : Function.Injective X)
    (hy : Function.Injective Y) (nz : τ ≠ 0) (nx : ∀ p, X p ≠ 0) (ny : ∀ q, Y q ≠ 0)
    (sep : ∀ p q, 1+τ*X p*Y q ≠ 0) (s t k h l : ℕ)
    (e : s+b-1=t+k) (sa : s ≤ a) (tb : t < b) (ha : h < a) (lb : l ≤ b) :
    (∏ q, Y q) * (∑ p, ∑ q,
      weight X p * weight Y q * (C (.inl p) + C (.inr q)) *
      (τ^s * X p ^ (s+h) * Y q ^ (t+l)) * (1+τ*X p*Y q)⁻¹) =
    τ^(2*a-1) * (τ⁻¹)^h * (∑ i,
      C i * (weight (special X Y τ) i * special X Y τ i ^ (b+h-l) * special X Y τ i ^ k)) := by
  simp only [mul_add,add_mul,sum_add_distrib,Fintype.sum_sum_type]
  congr 1
  · rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro p _
    have f := frac_sum Y (τ*X p) hy (mul_ne_zero nz (nx p)) (sep p) (t+l) (by omega)
    calc
      _ = weight X p * C (.inl p) * (∏ q, Y q) * τ^s * X p ^ (s+h) *
          (∑ q, weight Y q * Y q^(t+l) * (1+τ*X p*Y q)⁻¹) := by
        simp only [mul_sum];apply sum_congr rfl;intros;ring
      _ = (weight X p * (∏ q, Y q) * ∏ q, (1+τ*X p*Y q)⁻¹) * C (.inl p) *
          ((τ*X p)^(2*b-1)*((τ*X p)⁻¹)^(t+l)*τ^s*X p^(s+h)) := by rw [f];ring
      _ = _ := by
        rw [pow_left τ _ nz (nx p) s t k h l e lb (by omega),← scaled_weight_left X Y τ ny nz p]
        simp only [special,Sum.elim_inl];ring
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro q _
  have f := frac_sum X (τ*Y q) hx (mul_ne_zero nz (ny q))
    (fun p => by rw [mul_right_comm];exact sep p q) (s+h) (by omega)
  calc
    _ = weight Y q * C (.inr q) * (∏ q, Y q) * τ^s * Y q ^ (t+l) *
        (∑ p, weight X p * X p^(s+h) * (1+τ*Y q*X p)⁻¹) := by
      simp only [mul_sum];apply sum_congr rfl;intros;rw [mul_right_comm τ (Y q)];ring
    _ = weight Y q * (∏ q, Y q) * (∏ p, (1+τ*Y q*X p)⁻¹) * C (.inr q) *
        ((τ*Y q)^(2*a-1)*((τ*Y q)⁻¹)^(s+h)*τ^s*Y q^(t+l)) := by rw [f];ring
    _ = _ := by
      rw [pow_right (a:=a) (by omega) τ _ nz (ny q) s t k h l e lb (by omega),scaled_weight_right X Y τ (by omega) ny q]
      simp only [special,Sum.elim_inr,mul_right_comm τ (Y q)];ring

#print axioms collapse
end
end Harborth.TwoEven47.Rational
