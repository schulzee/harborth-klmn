import ThreeOdd47LiftDim
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

section
variable {Z : Type} [Field Z] (X : O a → Z) (Y : O b → Z) (τ : Z)
def special : T a b → Z := Sum.elim (fun p => τ * X p) (fun q => (Y q)⁻¹)
lemma scaled_weight_left (nz : ∀ q, Y q ≠ 0) (nt : τ ≠ 0) (p : O a) :
    τ ^ (2*a) * weight (special X Y τ) (.inl p) =
    weight X p * (∏ q, Y q) * (∏ q, (1 + τ * X p * Y q)⁻¹) := by
  have spl : weight (special X Y τ) (.inl p) =
      (∏ r ∈ univ.erase p, (τ*X p + τ*X r)⁻¹) * ∏ q, (τ*X p + (Y q)⁻¹)⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [special]
  have eq (q) : (τ*X p + (Y q)⁻¹)⁻¹ = Y q * (1 + τ * X p * Y q)⁻¹ := by
    rw [show τ*X p+(Y q)⁻¹=(1+τ*X p*Y q)/Y q by field_simp [nz];ring,
      inv_div,div_eq_mul_inv]
  rw [spl,← mul_assoc,show τ ^(2*a) = ∏ _ ∈ univ.erase p, τ by simp [O],← prod_mul_distrib]
  have v (r) : τ * (τ*X p + τ*X r)⁻¹ = (X p + X r)⁻¹ := by
    rw [← mul_add,mul_inv,← mul_assoc,mul_inv_cancel₀ nt,one_mul]
  simp_rw [eq,v]
  rw [prod_mul_distrib,mul_assoc]
  rfl

lemma scaled_weight_right (nz : ∀ q, Y q ≠ 0) (q : O b) :
    weight (special X Y τ) (.inr q) =
    weight Y q * Y q ^ (2*(a+b)) * (∏ r, Y r) * (∏ p, (1 + τ * X p * Y q)⁻¹) := by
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
    O,Fintype.card_fin,weight,Nat.add_sub_cancel]
  rw [← prod_erase_mul univ Y (mem_univ q)]
  rw [pow_succ,pow_mul (Y q) 2 (a+b),pow_add,pow_mul (Y q) 2 a,pow_mul (Y q) 2 b]
  ring
end

#print axioms scaled_weight_left
#print axioms scaled_weight_right

