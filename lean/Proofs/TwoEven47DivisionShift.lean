import TwoEven47DivisionDefs

/-! R95 Lemma 8.1. -/
namespace Harborth.TwoEven47.Inject.Division
open Harborth.Even47 (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem shift_next (h : Regular G T) (j : ℕ) : shift T (j+1) = X 1 * next T j := by
  rw [shift,if_neg (by omega),next,← sum_Ico_add' _ j (a+b) 1]
  by_cases k : j ≤ a+b
  · rw [sum_Ico_succ_top k]
    have stopT := stop h (i:=a+b+1) (by omega)
    rw [stopT,mul_zero,nsmul_zero,add_zero,mul_sum]
    apply sum_congr rfl
    intro l _
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.add_sub_add_right,mul_smul_comm]
    simp only [mono,pow_succ]
    congr 1
    ring
  · simp [Ico_eq_empty_of_le (show a+b ≤ j by omega),
      Ico_eq_empty_of_le (show a+b+1 ≤ j by omega)]

theorem pascal (T : Tail a b) (j : ℕ) :
    (∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.r l)) =
      shift T j + X 0 * shift T (j+1) := by
  by_cases k : j < a+b+1
  · rw [sum_eq_sum_Ico_succ_bot k,show shift T (j+1) = ∑ l ∈ Ico (j+1) (a+b+1), (l-1).choose j • (mono (l-(j+1)) l 0 0 * T.r l) by simp [shift],mul_sum]
    by_cases z : j = 0
    · subst j
      rw [shift_zero]
      simp only [Nat.choose_zero_right,Nat.sub_zero,one_nsmul,show (mono 0 0 0 0 : Poly a b) = 1 by simp [mono],
        one_mul]
      congr 1
      apply sum_congr rfl
      intro l hl
      have := mem_Ico.mp hl
      simp only [mono,show (X 0 : Poly a b)^l = X 0^(l-1) * X 0 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring
    · rw [shift,if_neg z,sum_eq_sum_Ico_succ_bot k,Nat.choose_self,Nat.choose_self]
      simp only [one_nsmul]
      rw [add_assoc (mono _ _ _ _ * _),← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro l hl
      have := mem_Ico.mp hl
      have eq : l.choose j = (l-1).choose (j-1) + (l-1).choose j := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ l),Nat.sub_add_cancel (by omega : 1 ≤ j)]
          using Nat.choose_succ_succ (l-1) (j-1)
      rw [eq,add_nsmul,mul_smul_comm]
      congr 2
      simp only [mono,show l-j = l-(j+1)+1 by omega,pow_succ]; ring
  · have z : j ≠ 0 := by omega
    simp [shift,z,Ico_eq_empty_of_le (show a+b+1 ≤ j by omega),
      Ico_eq_empty_of_le (show a+b+1 ≤ j+1 by omega)]

theorem step (h : Regular G T) (j : ℕ) : shift T j = coeffs T j + theta * next T j := by
  have eq : coeffs T j + v * next T j =
      ∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.r l) := by
    rw [coeffs,next,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    rw [T.recurs l,mul_add,nsmul_add,mul_smul_comm,mul_left_comm v]
  rw [theta,add_mul,add_comm (X 0 * X 1 * _),← add_assoc,eq,pascal,shift_next h,
    mul_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]


theorem coeffs_mem (H : Regular G T) (j : ℕ) :
    coeffs T j ∈ span a b (fun x y s t => x+j<a ∧ y<b ∧ s<a ∧ t<b) := by
  apply Submodule.sum_mem
  intro l h
  have := (mem_Ico.mp h).1
  apply nmem
  apply shift_mem (H.size l)
  unfold dim; intros; omega

theorem shift_bound (H : Regular G T) (j : ℕ) :
    shift T j ∈ span a b (fun x y s t => ∃ d, x+j+d<a ∧ y+d<b ∧ s<a+d ∧ t<b+d) := by
  by_cases h : j=0
  · subst j; rw [shift_zero]
    exact span_mono (by rintro x y s t ⟨d,k⟩; exact ⟨d,by omega⟩) (r_mem H 0)
  rw [shift,if_neg h]
  apply Submodule.sum_mem
  intro l hl
  have := (mem_Ico.mp hl).1
  apply nmem
  apply shift_mem (r_mem H l)
  rintro x y s t ⟨d,k⟩
  exact ⟨d,by omega⟩

#print axioms step
#print axioms shift_bound
end
end Harborth.TwoEven47.Inject.Division
