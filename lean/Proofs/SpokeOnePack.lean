import ParallelSmallOddSpoke
namespace Harborth.BasePaper.Spoke.One
open Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {K I : Type} [Field K] [Fintype I] {d : ℕ}

/-- Collect the two center degrees, keeping the terminal monomials as a table. -/
def pack (j : I → Fin (d+2)) (k : I → ℕ) (F : I → I → K)
    (r s : ℕ) : Box K (d+1) :=
  ∑ p, ∑ q, if k p = r ∧ k q = s then F p q • monoBiv (j p) (j q) else 0

theorem pack_entry (j : I → Fin (d+2)) (k : I → ℕ) (F : I → I → K)
    (inj : ∀ p q, j p = j q → k p = k q → p = q) (p q : I) :
    pack j k F (k p) (k q) (j p) (j q) = F p q := by
  classical
  simp only [pack,Finset.sum_apply]
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · rw [sum_eq_single_of_mem q (mem_univ _)]
    · simp [monoBiv]
    intro b _ hb
    by_cases h : k b = k q
    · have hn : j b ≠ j q := fun e => hb (inj _ _ e h)
      simp [h,monoBiv,Ne.symm hn]
    simp [h]
  intro a _ ha
  apply sum_eq_zero
  intro b _
  by_cases h : k a = k p
  · have hn : j a ≠ j p := fun e => ha (inj _ _ e h)
    split <;> simp [monoBiv,Ne.symm hn]
  simp [h]

private lemma select (x c : K) (n a : ℕ) :
    (∑ u : Fin n, if a = u.val then x^u.val*c else 0) = if a < n then x^a*c else 0 := by
  by_cases h : a < n
  · rw [if_pos h]
    rw [sum_eq_single_of_mem (⟨a,h⟩ : Fin n) (mem_univ _)]
    · simp
    intro i _ hi
    exact if_neg fun e => hi (Fin.ext e.symm)
  · rw [if_neg h]; exact sum_eq_zero fun i _ => if_neg (fun e => h (by omega))

theorem contract (j : I → Fin (d+2)) (k : I → ℕ) (F : I → I → K)
    (L : Box K (d+1) →ₗ[K] K) (x : K) (n s : ℕ) :
    L (∑ r : Fin n, x^r.val • pack j k F r.val s) =
    ∑ p, ∑ q, if k p < n ∧ k q = s then
      x^(k p) * (F p q * L (monoBiv (j p) (j q))) else 0 := by
  simp only [map_sum,map_smul,smul_eq_mul,pack,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases e : k q = s
  · simp only [e,and_true,apply_ite L,map_smul,map_zero,smul_eq_mul,mul_ite,
      mul_zero,select]
  · simp [e]

theorem contract₂ (j : I → Fin (d+2)) (k : I → ℕ) (F : I → I → K)
    (L : Box K (d+1) →ₗ[K] K) (x y : K) (n : ℕ) :
    L (∑ r : Fin n, x^r.val • ∑ s : Fin n, y^s.val • pack j k F r.val s.val) =
    ∑ p, ∑ q, if k p < n ∧ k q < n then
      y^(k q) * (x^(k p) * (F p q * L (monoBiv (j p) (j q)))) else 0 := by
  have e : (∑ r : Fin n, x^r.val • ∑ s : Fin n, y^s.val • pack j k F r.val s.val) =
      ∑ s : Fin n, y^s.val • ∑ r : Fin n, x^r.val • pack j k F r.val s.val := by
    simp only [smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [e,map_sum]
  simp only [map_smul,contract,smul_eq_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : k p < n
  · simp only [h,true_and,mul_ite,mul_zero,select]
  · simp [h]

end
end Harborth.BasePaper.Spoke.One
