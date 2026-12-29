import Even47ColumnPath
import Even47Velocity
namespace Harborth.Even47.Ordered
open Finset Harborth.EvenScalar Harborth.Paper2
noncomputable section
theorem velocity_mul {k : Type} [Field k] (δ : Velocity k) (x y : k) :
    δ (x*y) = x*δ y + y*δ x := δ.leibniz x y
variable {a d : ℕ} {D : B1 a d} {J : Slot a d} {ha : 0 < a}

theorem cost_zero (aa : 2 ≤ a) (dd : 2 ≤ d) (h : J ∈ W D ha) (sym : rev J = J)
    (hv : Vanish D J) (i : A d) : costAt J i = 0 := by
  obtain ⟨δ,hδ⟩ := velocity (fun v : T a d ⊕ T a d =>
    if Sum.inl (Sum.inr i) = v then 1 else 0)
  have du (j : A d) : δ (u j) = if i = j then 1 else 0 := by
    change δ (variableNode (.inl (.inr j))) = _
    simp [hδ]
  have ds (p : A a) : δ (s p) = 0 := by
    change δ (variableNode (.inl (.inl p))) = _
    simp [hδ]
  have dw (p : A a) : δ (weight s p) = 0 := by
    rw [weight_eq,lagWt_eq_lagrangeWeight]
    exact d_const s_injective δ ds p
  have dc (j : A d) : δ (costAt J j) = 0 := by
    simp only [costAt,map_sum,velocity_mul δ,d_sq,dw,ds,mul_zero,add_zero,sum_const_zero]
  have z := diagonal_path aa dd h sym
  rw [column_path hv sym] at z
  have e := congrArg δ z
  simp only [map_sum,map_zero,velocity_mul δ,d_sq,dc,du,mul_zero,add_zero,zero_add,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,mem_univ,if_true] at e
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero 2 (weight_nonzero u_injective i))

theorem off_moments (i : A d) (h : costAt J i = 0)
    {e l : ℕ} (he : e ≤ a) (hl : l < a) :
    ∑ p, ∑ r ∈ univ.erase p, weight s p * weight s r * s p ^ e * s r ^ l * J i p i r = 0 := by
  let emb : A a ↪ T a d ⊕ T a d := ⟨fun p => .inl (.inl p),
    by intro p q h; simpa using h⟩
  obtain ⟨δ,hδ,_⟩ := list_velocity emb (2*e)
  obtain ⟨η,hη,_⟩ := list_velocity emb (2*l+1)
  have der (p r : A a) (x : K a d) :
      η (δ (weight s p * weight s r * s p * x^2)) =
      (weight s p * weight s r * s p ^ e * s r ^ l * x)^2 := by
    rw [velocity_mul δ,d_sq,mul_zero,zero_add,velocity_mul η,d_sq,mul_zero,add_zero,
      pair_deriv s_injective he hl δ η hδ hη,mul_pow]
    ring
  have z := congrArg η (congrArg δ h)
  apply sq_eq_zero_iff.mp
  simp only [CharTwo.sum_sq]
  simpa only [costAt,map_sum,map_zero,der] using z

#print axioms cost_zero
#print axioms off_moments
end
end Harborth.Even47.Ordered
