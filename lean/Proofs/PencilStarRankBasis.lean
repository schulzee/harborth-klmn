import PencilProjective
namespace Harborth.BasePaper.Pencil.Star
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [Fintype I] {p q : ℕ}

open Polynomial
def evalV (f : Fin p → K) (x : K) := ∑ i, f i * x ^ i.val

omit [Fintype I] in
lemma roots {x : I → K} (inj : Function.Injective x) {s : Finset I} (hs : s.card < p) :
    ∃ f : Fin p → K, ∀ i, evalV f (x i) = 0 ↔ i ∈ s := by
  let P := ∏ j ∈ s, (X - C (x j))
  have deg : P.natDegree < p := (natDegree_prod_le s _).trans_lt (by simpa)
  refine ⟨fun i => P.coeff i.val,?_⟩
  intro i
  have h := congrArg (eval (x i)) (P.as_sum_range_C_mul_X_pow' deg)
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at h
  unfold evalV
  rw [Fin.sum_univ_eq_sum_range (fun k => P.coeff k * x i ^ k),← h]
  simp [P,eval_prod,prod_eq_zero_iff,sub_eq_zero,inj.eq_iff]

structure Data (K I : Type) [Field K] [Fintype I] (p q : ℕ) where
  x : I → K
  w : I → K
  idx : I ≃ Fin (p+q)
  inj : Function.Injective x
  ne : ∀ i, w i ≠ 0
  mom : ∀ d, d+2 ≤ p+q → ∑ i, w i * (x i)^d = 0

namespace Data
variable (A : Data K I p q)

def test (f : Fin p → K) (i : I) := A.w i * evalV f (A.x i)
def entry (z : Tensor K q) (i j : I) := value z (A.x i) (A.x j)

lemma prod_sum (f : Fin p → K) (g : Fin q → K) :
    ∑ i, A.test f i * evalV g (A.x i) = 0 := by
  simp only [test,evalV,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  rw [sum_comm]
  apply sum_eq_zero
  intro s _
  rw [← mul_zero (f s * g r), ← A.mom (r.val + s.val) (by omega),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_add]; ring

lemma row_sum (f : Fin p → K) (z : Tensor K q) (j : I) :
    ∑ i, A.test f i * A.entry z i j = 0 := by
  rw [← A.prod_sum f (fun r => ∑ s, z r s * (A.x j)^s.val)]
  apply sum_congr rfl
  intro i _
  unfold entry value pairing evalV
  simp only [sum_mul,powers]
  congr 1
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  ring

lemma col_sum (f : Fin p → K) (z : Tensor K q) (j : I) :
    ∑ i, A.test f i * A.entry z j i = 0 := by
  simpa only [entry,value,pair_swap] using A.row_sum f z.transpose j

def sym (z : Tensor K q) (i j : I) := A.entry z i j + A.entry z j i

lemma sym_sum (f : Fin p → K) (z : Tensor K q) (j : I) :
    ∑ i, A.test f i * A.sym z i j = 0 := by
  simp only [sym,mul_add,sum_add_distrib,row_sum,col_sum,add_zero]

lemma short_support {u : I → K} (S : Finset I) (size : S.card ≤ p)
    (outside : ∀ i, i ∉ S → u i = 0) (orth : ∀ f, ∑ i, A.test f i * u i = 0) :
    ∀ i, u i = 0 := by
  intro i
  by_cases hi : i ∈ S
  · obtain ⟨f,hf⟩ := roots A.inj (s:= S.erase i) (p:=p) ((card_erase_lt_of_mem hi).trans_le size)
    have h := orth f
    rw [sum_eq_single_of_mem i (mem_univ _)] at h
    · exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (A.ne i) (by rw [Ne,hf]; simp))
    · intro j _ ne
      by_cases hj : j ∈ S
      · simp [test,(hf j).mpr (mem_erase.mpr ⟨ne,hj⟩)]
      · rw [outside j hj,mul_zero]
  · exact outside i hi

end Data
end
end Harborth.BasePaper.Pencil.Star
