import SpokeBalanceFill
namespace Harborth.BasePaper.Spoke
open Pencil Harborth.ParallelSmallOdd Harborth.Upper Harborth.Ribbon Finset
noncomputable section
variable {l m n : ℕ} {K : Type} [Field K]

lemma join_sum (k : Fin n) (v : Grid.Term l m → K) (A : Fin l × Fin m → K)
    (f : Edge l m n → K) :
    ∑ e, joinChain k v A e * f e =
      (∑ u, v u * f (starC k u)) + ∑ p, A p * f (.inl p) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,joinChain,starC,Sum.elim_inl,
    Sum.elim_inr,ite_mul,zero_mul]
  conv_lhs => rhs; rhs; rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,if_true]
  abel

variable [CharP K 2] (D : TripArc.Stars l m n)

lemma grid_pair (A B : Fin l × Fin m → K) (hA : marg A = 0) (hB : marg B = 0) :
    (∑ p, ∑ q, A p * B q * D.matrix K (.inl p) (.inl q)) = 0 := by
  simpa [Fintype.sum_sum_type,gridChain] using
    D.matrix_product (cycle_grid A hA) (cycle_grid B hB)

/-- Changing the first chain by a cycle has no effect against a second cycle. -/
theorem tree (i : Fin l) (j : Fin m) (A B : Fin l × Fin m → K) (hB : marg B = 0) :
    (∑ p, ∑ q, A p * B q * D.matrix K (.inl p) (.inl q)) =
    ∑ p, ∑ q, fill i j (marg A) p * B q * D.matrix K (.inl p) (.inl q) := by
  have h := grid_pair D (A+fill i j (marg A)) B
    (by rw [marg_add,marg_fill i j _ (sum_marg A)]; funext u; exact CharTwo.add_self_eq_zero _) hB
  simp only [Pi.add_apply,add_mul,sum_add_distrib] at h
  rw [← CharTwo.sub_eq_add,sub_eq_zero] at h
  exact h

lemma ordered_pair (rev : Bool) (x y : Edge l m n → K)
    (hx : cycle PL.first PL.lastV x) (hy : cycle PL.first PL.lastV y) :
    (∑ e, ∑ f, x e * y f * (if rev then D.matrix K f e else D.matrix K e f)) = 0 := by
  cases rev
  · exact D.matrix_product hx hy
  · rw [sum_comm]
    simpa only [mul_comm (x _),if_true] using D.matrix_product hy hx

theorem mixed_cycle_balance (k : Fin n) (rev : Bool) (v : Grid.Term l m → K)
    (A B : Fin l × Fin m → K) (hA : marg A = v) (hB : marg B = 0) :
    (∑ u, ∑ q, v u * B q * (if rev then D.matrix K (.inl q) (starC k u)
      else D.matrix K (starC k u) (.inl q))) =
    ∑ p, ∑ q, A p * B q * (if rev then D.matrix K (.inl q) (.inl p)
      else D.matrix K (.inl p) (.inl q)) := by
  have h := ordered_pair D rev _ _ (cycle_join k v A hA) (cycle_grid B hB)
  simp_rw [mul_assoc,← mul_sum] at h ⊢
  rw [join_sum,← CharTwo.sub_eq_add,sub_eq_zero] at h
  simpa only [Fintype.sum_sum_type,gridChain,zero_mul,sum_const_zero,add_zero] using h

#print axioms tree
#print axioms cycle_marg
#print axioms mixed_cycle_balance
end
end Harborth.BasePaper.Spoke
