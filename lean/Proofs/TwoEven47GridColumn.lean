import TwoEven47GridFree
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

theorem column (h : J ∈ spanOf (support a d)) (hv : Vanish D J) :
    R D (wu a d * J * rev J) = ∑ i, weight u i ^ 2 * u i *
      ∑ p, weight s p ^ 2 * s p * J i p i p ^ 2 := by
  change slotSum D _ = _
  unfold slotSum
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← off_column h i,← column_swap D i (fun p r => s p * (J i p i r * J i r i p)),mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← sum_erase_add _ _ (mem_univ p),mul_sum]
  simp only [Pi.mul_apply,wu,CharTwo.add_self_eq_zero,zero_mul,mul_zero,sum_const_zero,add_zero]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_eq_single i]
  · simp only [rev]; ring
  · intro q _ hq
    have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases bits (D.R (.inl (p,i)) (.inl (r,q))) with e|e
    · simp [entry,e]
    · rw [hv i p q r (mem_erase.mp hr).1.symm (Ne.symm hq) e]; ring
  · simp


#print axioms column
end
end Harborth.TwoEven47.Grid
