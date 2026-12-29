import Even47Moment
import Even47Leading
namespace Harborth.TwoEven47.Rational
open Even47 Finset Even47.Limits
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

variable {Z : Type} [Field Z] [CharP Z 2] (Y : Fin b → Z) (z : Z)
lemma frac_sum (hy : Function.Injective Y) (nz : z ≠ 0)
    (sep : ∀ q, 1+z*Y q ≠ 0) (h : ℕ) (hh : h < b) :
    ∑ q, weight Y q * Y q ^ h * (1+z*Y q)⁻¹ =
    z ^ (b-1) * (z⁻¹) ^ h * ∏ q, (1+z*Y q)⁻¹ := by
  let W : Fin b ⊕ Unit → Z := Sum.elim Y (fun _ => z⁻¹)
  have eq (q) : z⁻¹ + Y q = (1 + z * Y q) / z := by field_simp
  have ne (q) : z⁻¹ ≠ Y q := fun e => sep q (by rw [← e,mul_inv_cancel₀ nz,CharTwo.add_self_eq_zero])
  have hw : Function.Injective W := by
    rintro (q|⟨⟩) (r|⟨⟩) e
    · exact congrArg _ (hy e)
    · exact False.elim (ne q e.symm)
    · exact False.elim (ne r e)
    · rfl
  have pw := Even47.power hw h (by simp;omega)
  rw [if_neg (by simp;omega),Fintype.sum_sum_type,Fintype.sum_unique (ι:=Unit)] at pw
  have wt (q) : weight W (.inl q) = weight Y q * (z * (1+z*Y q)⁻¹) := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [W,add_comm (Y q) z⁻¹,eq,div_eq_mul_inv]
  have wu : weight W (.inr default) = z ^ (b) * ∏ q, (1+z*Y q)⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [W,eq,div_eq_mul_inv,prod_mul_distrib]
  apply mul_left_cancel₀ nz
  convert CharTwo.add_eq_zero.mp pw using 1
  · simp only [mul_sum,wt,W,Sum.elim_inl]
    apply sum_congr rfl; intros; ring
  rw [wu,show z^b=z^(b-1)*z by rw [← pow_succ,Nat.sub_add_cancel (by omega)]];simp only [W,Sum.elim_inr];ring


#print axioms frac_sum
end
end Harborth.TwoEven47.Rational
