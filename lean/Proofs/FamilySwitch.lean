import FamilyMoments

namespace Harborth.Family.Switch
variable {K : Type} [Field K]

/-- The rectangle law is only available on rectangles avoiding the
    diagonal. The diagonal itself has no role in the conclusion. -/
theorem offdiag (D : Fin 11 → Fin 11 → K)
    (rect : ∀ a b i j, a ≠ i → a ≠ j → b ≠ i → b ≠ j →
      D a i + D b j = D a j + D b i) :
    ∃ f g : Fin 11 → K, ∀ i j, i ≠ j → D i j = f i + g j := by
  let R := fun i j => D i j - D i 0 - D 0 j
  have row (i j k : Fin 11) (ij : i ≠ j) (ik : i ≠ k) (nj : j ≠ 0) (nk : k ≠ 0) :
      R i j = R i k := by
    unfold R
    linear_combination rect i 0 j k ij ik nj.symm nk.symm
  have col (i j k : Fin 11) (ik : i ≠ k) (jk : j ≠ k) (ni : i ≠ 0) (nj : j ≠ 0) :
      R i k = R j k := by
    unfold R
    linear_combination rect i j k 0 ik ni jk nj
  let c := R 1 2
  have same (i j : Fin 11) (ij : i ≠ j) (ni : i ≠ 0) (nj : j ≠ 0) : R i j = c := by
    let k : Fin 11 := if i = 2 then 3 else 2
    have ik : i ≠ k := by unfold k; split <;> simp_all
    have nk : k ≠ 0 := by unfold k; split <;> decide
    have ok : (1 : Fin 11) ≠ k := by unfold k; split <;> decide
    exact (row i j k ij ik nj nk).trans ((col i 1 k ik ok ni (by decide)).trans
      (row 1 k 2 ok (by decide) nk (by decide)))
  refine ⟨fun i => if i = 0 then -c else D i 0, fun j => if j = 0 then 0 else D 0 j + c, ?_⟩
  intro i j ij
  by_cases ni : i = 0
  · subst i; simp [Ne.symm ij]
  by_cases nj : j = 0
  · simp [nj,ni]
  simp only [if_neg ni,if_neg nj]
  have eq := same i j ij ni nj
  unfold R at eq
  linear_combination eq

/-- (collapseH). f,g are the source and target terms; D is independent
    of the column. The omitted-variable sums are the only input needed
    from the three degree caps. -/
theorem collapse {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (w : I → K) (b : J → K) (D : I → I → K) (f g η : I → J → K)
    (W : I → J → I → K)
    (rows : ∀ j q, ∑ p, w p * W p j q = 0)
    (cols : ∀ p q, ∑ j, b j * W p j q = 0)
    (last : ∀ p j, ∑ q, w q * W p j q = 0) :
    ∑ p, ∑ j, ∑ q, w p * b j * w q *
      (D p q + f p j + g q j + if p = q then η p j else 0) * W p j q =
    ∑ p, ∑ j, w p ^ 2 * b j * η p j * W p j p := by
  have cD (p) : ∑ j, ∑ q, w p * b j * w q * D p q * W p j q = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro q _
    convert congrArg (fun v => w p * w q * D p q * v) (cols p q) using 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp
  have cf (p j) : ∑ q, w p * b j * w q * f p j * W p j q = 0 := by
    convert congrArg (fun v => w p * b j * f p j * v) (last p j) using 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp
  have cg : ∑ p, ∑ j, ∑ q, w p * b j * w q * g q j * W p j q = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro q _
    convert congrArg (fun v => b j * w q * g q j * v) (rows j q) using 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp
  simp only [mul_add,add_mul,Finset.sum_add_distrib,cf,cD,cg,
    zero_add,add_zero]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · rw [if_pos rfl]; ring
  · intro q _ h
    simp [Ne.symm h]

/-- (switch). On a zero-diagonal array one may include the diagonal
    in both tournament sums. The proof works with a difference of the
    forms in arbitrary characteristic. -/
theorem switch {I : Type} [Fintype I] (b η : I → K) (R A : I → I → K) :
    (∑ i, ∑ j, b i * b j * (R i j + η i + η j) * A i j) -
      (∑ i, ∑ j, b i * b j * R i j * A i j) =
      ∑ j, b j * η j * ∑ i, b i * (A i j + A j i) := by
  simp only [mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_assoc,add_sub_cancel_left,add_comm,Finset.sum_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

#print axioms offdiag
#print axioms collapse
#print axioms switch
end Harborth.Family.Switch
