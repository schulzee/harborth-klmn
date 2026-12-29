import EvenScalarCTwo
namespace Harborth.EvenScalar.Grid
open Polynomial
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {L : Coeff K}
variable {G : Grid K (2*a) (2*d)}

def next (L : Coeff K) : Coeff K :=
  fun f e g h => quotient (fun e h => L f e g h) e h

theorem anti_sum (s : StageCaps a d i L)
    (z : ∀ r f g, onDiag a L (G.s r) f g = 0)
    (f g n : ℕ) : (∑ e ∈ Finset.range (n+1), L f e g (n-e)) = 0 := by
  let F (e h : Fin (a+2)) := C (L f e g h) * Polynomial.X^(e.val+h.val)
  let P := ∑ e, ∑ h, F e h
  have zp : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ G.hs
    · intro r
      simpa only [P,F,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,pow_add,onDiag] using z r f g
    rw [Fintype.card_fin]
    have := G.row
    refine lt_of_le_of_lt ?_ (show 2*a-2 < 2*a by omega)
    apply natDegree_sum_le_of_forall_le
    intro e _
    apply natDegree_sum_le_of_forall_le
    intro h _
    by_cases w : L f e g h = 0
    · simp [F,w]
    have := s _ _ _ _ w
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
  have eq : P.coeff n = 0 := by rw [zp,coeff_zero]
  have row (e : Fin (a+2)) : (∑ h, (F e h).coeff n) =
      if e.val ≤ n then L f e g (n-e.val) else 0 := by
    by_cases le : e.val ≤ n
    · rw [if_pos le]
      by_cases hi : n-e.val < a+2
      · rw [Finset.sum_eq_single_of_mem (⟨n-e.val,hi⟩ : Fin (a+2)) (Finset.mem_univ _)]
        · simp [F,coeff_C_mul,coeff_X_pow,show e.val+(n-e.val) = n by omega]
        intro j _ ne
        simp only [Ne,Fin.ext_iff] at ne
        simp [F,coeff_C_mul,coeff_X_pow,show n ≠ e.val+j.val by omega]
      have w : L f e g (n-e.val) = 0 := by by_contra nz; have := s _ _ _ _ nz; omega
      rw [w]
      apply Finset.sum_eq_zero
      intro j _
      simp [F,coeff_C_mul,coeff_X_pow,show n ≠ e.val+j.val by omega]
    rw [if_neg le]
    apply Finset.sum_eq_zero
    intro j _
    simp [F,coeff_C_mul,coeff_X_pow,show n ≠ e.val+j.val by omega]
  simp only [P,finsetSum_coeff,row] at eq
  let b (r : ℕ) := if r ≤ n then L f r g (n-r) else 0
  have h : ∑ r ∈ Finset.range (a+2), b r = 0 :=
    (Fin.sum_univ_eq_sum_range b (a+2)).symm.trans eq
  have t : (∑ r ∈ Finset.range (a+n+2), b r) = 0 := by
    rw [← Finset.sum_subset (Finset.range_mono (show a+2 ≤ a+n+2 by omega)) _ ,h]
    intro r _ nr
    simp only [Finset.mem_range] at nr
    have w : L f r g (n-r) = 0 := by by_contra nz; have := s _ _ _ _ nz; omega
    simp [b,w]
  rw [← Finset.sum_subset (Finset.range_mono (show n+1 ≤ a+n+2 by omega)) (f := b)
    (by intro r _ nr; simp only [Finset.mem_range] at nr; simp [b,show ¬ r ≤ n by omega])] at t
  refine Eq.trans ?_ t
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Finset.mem_range] at hr
  simp [b,show r ≤ n by omega]

theorem exact_division [CharP K 2] (s : StageCaps a d i L)
    (z : ∀ r f g, onDiag a L (G.s r) f g = 0) : Divide L (next L) := by
  intro f e g h
  cases e with
  | zero =>
    have hz := anti_sum s z f g h
    cases h with
    | zero => simpa using hz
    | succ h =>
      rw [Finset.sum_range_succ' _ (h+1)] at hz
      simp only [Nat.add_sub_add_right,Nat.sub_zero] at hz
      simp only [lt_self_iff_false,if_false,zero_add,Nat.succ_pos,if_true,Nat.add_sub_cancel]
      apply sub_eq_zero.mp
      rw [CharTwo.sub_eq_add,add_comm]
      simpa [next,quotient,Nat.add_comm 1] using hz
  | succ e =>
    cases h with
    | zero => simp [next,quotient]
    | succ h =>
      simp only [Nat.succ_pos,if_true,Nat.add_sub_cancel,next,quotient_succ]
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

#print axioms exact_division
end
end Harborth.EvenScalar.Grid
