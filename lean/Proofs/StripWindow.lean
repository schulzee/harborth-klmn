import PencilStarRankSym

/-! Card 120, Lemma 2 (S1). Shift the linear order cyclically.
After the last test is supported on p+1 successive nodes, the first
contraction has support of size at most p, hence vanishes. -/
namespace Harborth.BasePaper.Pencil.Strip
open Finset
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [Fintype I] [CharP K 2] {p : ℕ}

variable (A : Star.Data K I p p) (hp : 0 < p) (S : I → I → K)
    (sym : ∀ i j, S i j = S j i)
    (mom : ∀ i f, ∑ j, A.test f j * S i j = 0)
    (tri : ∀ g f, (∑ i, ∑ j, if A.idx i < A.idx j then
      A.test g i * A.test f j * S i j else 0) = 0)
include sym mom tri

private lemma rotate (r : I) (g f : Fin p → K) :
    (∑ i, ∑ j, if A.dist r i < A.dist r j then
      A.test g i * A.test f j * S i j else 0) = 0 := by
  let W (i j : I) := A.test g i * A.test f j * S i j
  have turn (i j : I) : (if A.dist r i < A.dist r j then W i j else 0) =
      (if A.idx i < A.idx j then W i j else 0) +
      (if A.idx i < A.idx r then W i j else 0) +
      (if A.idx j < A.idx r then W i j else 0) := by
    unfold Star.Data.dist
    split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]
  have row : (∑ i, ∑ j, if A.idx i < A.idx r then W i j else 0) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : A.idx i < A.idx r
    · simp only [if_pos h,W,mul_assoc,← mul_sum,mom,mul_zero]
    simp [h]
  have col : (∑ i, ∑ j, if A.idx j < A.idx r then W i j else 0) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    by_cases h : A.idx j < A.idx r
    · have eq (i : I) : W i j = A.test f j * (A.test g i * S j i) := by
        unfold W; rw [sym i j]; ring
      simp only [if_pos h,eq,← mul_sum,mom,mul_zero]
    simp [h]
  change (∑ i, ∑ j, if A.dist r i < A.dist r j then W i j else 0) = 0
  simp only [turn,sum_add_distrib,row,col,add_zero]
  exact tri g f

private lemma contract (r : I) (f : Fin p → K)
    (hf : ∀ j, A.test f j = 0 ↔ p < A.dist r j) (i : I) :
    ∑ j, (if A.dist r i < A.dist r j then A.test f j * S i j else 0) = 0 := by
  let T (u : I) := ∑ j, if A.dist r u < A.dist r j then A.test f j * S u j else 0
  have sz := A.card_band r (fun k => k < p) (range p) (by simp)
  rw [card_range] at sz
  apply A.short_support _ sz (u:=T) _ _ i
  · intro u out
    simp at out
    apply sum_eq_zero
    intro j _
    split
    · rw [(hf j).mpr (by omega),zero_mul]
    · rfl
  intro g
  simpa only [T,mul_sum,mul_ite,mul_zero,mul_assoc] using rotate A S sym mom tri r g f

include hp
private lemma near : ∀ d ≤ p, ∀ i j, i ≠ j → A.dist i j = d → S i j = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd i j ne h
    let r := A.shift j p
    have e : A.dist r j = p := by
      conv_lhs => rhs; rw [← A.shift_twice rfl j]
      exact A.dist_shift r (by omega)
    have lt : A.dist r i < A.dist r j := by
      by_contra bad
      have t : A.dist r j < A.dist r i := lt_of_le_of_ne (not_lt.mp bad)
        ((A.dist_inj r).ne ne.symm)
      have back := A.dist_sub t
      have bd := A.dist_lt r i
      have total : A.dist i j + A.dist j i = p+p := by
        have := A.idx.injective.ne ne
        unfold Star.Data.dist
        split_ifs <;> omega
      omega
    obtain ⟨f,hf⟩ := A.window hp r
    have z := contract A S sym mom tri r f hf i
    rw [sum_eq_single_of_mem j (mem_univ _)] at z
    · rw [if_pos lt] at z
      exact (mul_eq_zero.mp z).resolve_left (by simp [hf,e])
    intro k _ nk
    by_cases high : p < A.dist r k
    · simp [(hf k).mpr high]
    split
    next inc =>
      have nk' := (A.dist_inj r).ne nk
      have dist := A.dist_sub lt
      have small : A.dist i k < d := by rw [A.dist_sub inc]; omega
      rw [ih _ small (by omega) i k (fun he => inc.ne (congrArg _ he)) rfl,mul_zero]
    · rfl

theorem window (i j : I) (ne : i ≠ j) : S i j = 0 := by
  by_cases h : A.dist i j ≤ p
  · exact near A hp S sym mom tri _ h i j ne rfl
  have rev : A.dist j i ≤ p := by
    unfold Star.Data.dist at h ⊢
    split_ifs at h ⊢ <;> omega
  rw [sym i j]
  exact near A hp S sym mom tri _ rev j i ne.symm rfl

omit sym mom tri in
theorem tensor_zero (z : Tensor K p)
    (s : ∀ i j, A.entry z i j = A.entry z j i)
    (t : ∀ g f, (∑ i, ∑ j, if A.idx i < A.idx j then
      A.test g i * A.test f j * A.entry z i j else 0) = 0) : z = 0 := by
  apply A.faithful hp
  intro i
  apply A.short_support {i} (by rw [card_singleton]; omega) (u:=A.entry z i) _
    (fun f => A.col_sum f z i)
  intro j hj
  exact window A hp (A.entry z) s (fun b f => A.col_sum f z b) t i j
    (fun e => hj (by simp [e]))

#print axioms window
#print axioms tensor_zero
end
end Harborth.BasePaper.Pencil.Strip
