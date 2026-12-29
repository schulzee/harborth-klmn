import PoleCoefficientsDivision
namespace Harborth.EvenStage.Eight
open Harborth.PoleCoefficients Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}

variable (D : Data K m n) (η : Fin n → Fin m → Bool)

def switch : Data K m n :=
  { D with bit := fun p i q j => if i = j then D.bit p i q j ^^ η i p ^^ η i q else D.bit p i q j }

def valBit (K : Type) [Field K] (b : Bool) : K := if b then 1 else 0

variable [CharP K 2]

lemma switch_matrix (p i q j) :
    (switch D η).matrix p i q j = D.matrix p i q j +
      if i = j then valBit K (η i p) + valBit K (η i q) else 0 := by
  by_cases h : i = j
  · simp only [Data.matrix,switch,if_pos h,valBit]
    cases D.bit p i q j <;> cases η i p <;> cases η i q <;> simp [CharTwo.add_self_eq_zero]
  · simp [switch,Data.matrix,h]

lemma switch_adj (adj : Adjacency D.matrix) : Adjacency (switch D η).matrix := by
  intro p i q j
  rw [switch_matrix,switch_matrix,← adj p i q j]
  by_cases h : i = j
  · subst j; simp [add_comm (valBit K (η i q))]
  · simp [h,Ne.symm h]

lemma switch_orth (ho : orthogonal D.matrix) : orthogonal (switch D η).matrix := by
  intro A C ha hc
  have e (p i) : (∑ q, ∑ j, (switch D η).matrix p i q j * C q j) =
      (∑ q, ∑ j, D.matrix p i q j * C q j) + ∑ q, valBit K (η i q) * C q i := by
    simp only [switch_matrix,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,
      if_true,← mul_sum,hc.2,mul_zero,zero_add]
  simp only [bil,e,mul_add,sum_add_distrib]
  rw [show (∑ p, ∑ i, A p i * ∑ q, ∑ j, D.matrix p i q j * C q j) = 0 from ho A C ha hc,
    zero_add,sum_comm]
  simp only [← sum_mul,ha.2,zero_mul,sum_const_zero]

omit [CharP K 2] in
lemma switch_cross (E : Data K (2*a+1) (2*d)) (v : Fin (2*d) → Fin (2*a+1) → Bool)
    {W : Func K} (hz : ZeroCross E W) : ZeroCross (switch E v) W := by
  intro p i q j h k z
  exact hz p i q j h k (by simpa [switch,k] using z)

#print axioms switch_adj
#print axioms switch_orth
end
end Harborth.EvenStage.Eight
