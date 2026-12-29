import TwoEven47GridPartial
namespace Harborth.TwoEven47.Rational
open Even47 Finset Even47.Limits
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

section
variable {Z : Type} [Field Z] (X : Fin a → Z) (Y : Fin b → Z) (τ : Z)
def special : Fin a ⊕ Fin b → Z := Sum.elim (fun p => τ * X p) (fun q => (Y q)⁻¹)
lemma scaled_weight_left (nz : ∀ q, Y q ≠ 0) (nt : τ ≠ 0) (p : Fin a) :
    τ ^ (a-1) * weight (special X Y τ) (.inl p) =
    weight X p * (∏ q, Y q) * (∏ q, (1 + τ * X p * Y q)⁻¹) := by
  have spl : weight (special X Y τ) (.inl p) =
      (∏ r ∈ univ.erase p, (τ*X p + τ*X r)⁻¹) * ∏ q, (τ*X p + (Y q)⁻¹)⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [special]
  have eq (q) : (τ*X p + (Y q)⁻¹)⁻¹ = Y q * (1 + τ * X p * Y q)⁻¹ := by
    rw [show τ*X p+(Y q)⁻¹=(1+τ*X p*Y q)/Y q by field_simp [nz];ring,
      inv_div,div_eq_mul_inv]
  rw [spl,← mul_assoc,show τ ^(a-1) = ∏ _ ∈ univ.erase p, τ by simp,← prod_mul_distrib]
  have v (r) : τ * (τ*X p + τ*X r)⁻¹ = (X p + X r)⁻¹ := by
    rw [← mul_add,mul_inv,← mul_assoc,mul_inv_cancel₀ nt,one_mul]
  simp_rw [eq,v]
  rw [prod_mul_distrib,mul_assoc]
  rfl

lemma scaled_weight_right (ha : 0 < a) (nz : ∀ q, Y q ≠ 0) (q : Fin b) :
    weight (special X Y τ) (.inr q) =
    weight Y q * Y q ^ (a+b-2) * (∏ r, Y r) * (∏ p, (1 + τ * X p * Y q)⁻¹) := by
  have spl : weight (special X Y τ) (.inr q) =
      (∏ p, ((Y q)⁻¹ + τ*X p)⁻¹) * ∏ r ∈ univ.erase q, ((Y q)⁻¹ + (Y r)⁻¹)⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [special]
  have e (p) : ((Y q)⁻¹ + τ*X p)⁻¹ = Y q * (1 + τ * X p * Y q)⁻¹ := by
    rw [show (Y q)⁻¹+τ*X p=(1+τ*X p*Y q)/Y q by field_simp [nz],
      inv_div,div_eq_mul_inv]
  have h (r) : ((Y q)⁻¹ + (Y r)⁻¹)⁻¹ = (Y q + Y r)⁻¹ * Y q * Y r := by
    rw [show (Y q)⁻¹+(Y r)⁻¹=(Y q+Y r)/(Y q*Y r) by field_simp [nz];ring,
      inv_div,div_eq_mul_inv];ring
  rw [spl]
  simp only [e,h,prod_mul_distrib,prod_const,card_univ,card_erase_of_mem,mem_univ,
    Fintype.card_fin,weight]
  rw [← prod_erase_mul univ Y (mem_univ q)]
  have hq := q.isLt
  have eq : Y q ^ a * Y q ^ (b-1) = Y q ^ (a+b-2) * Y q := by
    rw [← pow_add,← pow_succ]
    congr 1
    omega
  rw [← mul_assoc,mul_left_comm,mul_right_comm (Y q ^ a),eq];ring
end

#print axioms scaled_weight_left
#print axioms scaled_weight_right
end
end Harborth.TwoEven47.Rational
