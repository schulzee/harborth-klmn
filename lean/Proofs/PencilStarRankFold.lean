import PencilStarRankRotate
namespace Harborth.BasePaper.Pencil.Star
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [Fintype I] {p q : ℕ}

namespace Data
variable (A : Data K I p q)

def Kernel (z : Tensor K q) :=
  ∀ f g : Fin p → K, (∑ i, ∑ j, if A.idx i < A.idx j then
    (A.test f i * A.test g j + A.test g i * A.test f j) * A.entry z j i else 0) = 0

def turn (z : Tensor K q) (i j : I) :=
  (if A.idx i < A.idx j then A.entry z j i else 0) +
  (if A.idx j < A.idx i then A.entry z i j else 0)

def folded (z : Tensor K q) (r i j : I) :=
  if i = j then A.entry z i i else if A.dist r i < A.dist r j then A.sym z i j else 0

def H (z : Tensor K q) (r : I) (f : Fin p → K) (j : I) :=
  ∑ i, A.test f i * A.folded z r i j

lemma turn_zero (z : Tensor K q) (hz : A.Kernel z) (f g : Fin p → K) :
    ∑ j, ∑ i, A.test g j * A.test f i * A.turn z i j = 0 := by
  simp only [turn,mul_add,sum_add_distrib]
  rw [sum_comm]
  specialize hz f g
  simp only [add_mul,ite_add_zero,sum_add_distrib] at hz
  convert hz using 2
  all_goals
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    split_ifs <;> ring

variable [CharP K 2]

lemma fold_eq (z : Tensor K q) (r i j : I) : A.folded z r i j =
    A.turn z i j + A.entry z i j +
      (if A.idx i < A.idx r then A.sym z i j else 0) +
      (if A.idx j < A.idx r then A.sym z i j else 0) := by
  unfold folded turn sym dist
  rcases lt_trichotomy (A.idx i) (A.idx j) with w|w|w
  · have ne : i ≠ j := by exact fun eq => w.ne (congrArg _ eq)
    rw [if_neg ne]
    split_ifs <;> first | omega | simp only [zero_add,CharTwo.add_self_eq_zero,add_comm] 
  · obtain rfl := A.idx.injective w
    simp [CharTwo.add_self_eq_zero]
  · have ne : i ≠ j := by exact fun eq => w.ne (congrArg _ eq.symm)
    rw [if_neg ne]
    split_ifs <;> first | omega | simp only [zero_add,CharTwo.add_self_eq_zero]

lemma orth (z : Tensor K q) (hz : A.Kernel z) (r : I) (f g : Fin p → K) :
    ∑ j, A.test g j * A.H z r f j = 0 := by
  simp only [H,mul_sum,← mul_assoc,fold_eq,mul_add,sum_add_distrib,turn_zero _ _ hz]
  have e : (∑ j, ∑ i, A.test g j * A.test f i * A.entry z i j) = 0 := by
    apply sum_eq_zero; intro j _
    simp only [mul_assoc,← mul_sum,A.row_sum,mul_zero]
  have d : (∑ j, ∑ i, A.test g j * A.test f i *
      (if A.idx j < A.idx r then A.sym z i j else 0)) = 0 := by
    apply sum_eq_zero; intro j _
    by_cases t : A.idx j < A.idx r <;> simp only [t,if_true,if_false,mul_assoc,← mul_sum,A.sym_sum,mul_zero,sum_const_zero]
  have c : (∑ j, ∑ i, A.test g j * A.test f i *
      (if A.idx i < A.idx r then A.sym z i j else 0)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero; intro i _
    have hs (j) : A.sym z i j = A.sym z j i := add_comm _ _
    by_cases t : A.idx i < A.idx r
    · simp only [if_pos t,mul_comm _ (A.test f i),mul_assoc,← mul_sum,hs,A.sym_sum,mul_zero]
    · simp [t]
  rw [e,d,c]; simp

end Data
end
end Harborth.BasePaper.Pencil.Star
