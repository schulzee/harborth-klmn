import Descent

namespace Harborth.Two
open Polynomial Finset

/-- K2mn, Lemma 3.3, Stage 1. Split the roots outside the ordinary row
    r between two factors, prescribing the special rows i and j separately. -/
theorem rowIsolation {K : Type} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin (m+2) → K) (hx : Function.Injective x)
    (i j r : Fin (m+2)) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    ∃ L R : K[X], L.natDegree ≤ (m-1)/2+1 ∧ R.natDegree ≤ m/2+1 ∧
      L.eval (x i) = 0 ∧ R.eval (x j) = 0 ∧
      L.eval (x r) ≠ 0 ∧ R.eval (x r) ≠ 0 ∧
      ∀ s, s ≠ r → L.eval (x s) * R.eval (x s) = 0 := by
  let T := univ.erase r
  have hj : j ∈ T := mem_erase.mpr ⟨hjr, mem_univ _⟩
  have hi : {i} ⊆ T.erase j := singleton_subset_iff.mpr <|
    mem_erase.mpr ⟨hij, mem_erase.mpr ⟨hir, mem_univ _⟩⟩
  have cardT : T.card = m+1 := by simp [T, card_erase_of_mem]
  have cap : (m-1)/2+1 ≤ (T.erase j).card := by
    rw [card_erase_of_mem hj, cardT]
    omega
  obtain ⟨A, hiA, ha, cardA⟩ := exists_subsuperset_card_eq hi (by simp) cap
  have hAT : A ⊆ T := ha.trans (erase_subset _ _)
  have hjB : j ∈ T \ A := mem_sdiff.mpr ⟨hj, fun h => (mem_erase.mp (ha h)).1 rfl⟩
  let factors (S : Finset (Fin (m+2))) := ∏ t ∈ S, (X - C (x t))
  have deg (S) : (factors S).natDegree = S.card := by
    unfold factors
    rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C (x t))]
    simp
  have zero {S s} (hs : s ∈ S) : (factors S).eval (x s) = 0 := by
    unfold factors
    rw [eval_prod]
    exact prod_eq_zero hs (by simp)
  have nz {S} (hs : S ⊆ T) : (factors S).eval (x r) ≠ 0 := by
    unfold factors
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun h => (mem_erase.mp (hs ht)).1 (hx h.symm))
  refine ⟨factors A, factors (T \ A), ?_, ?_, zero (singleton_subset_iff.mp hiA),
    zero hjB, nz hAT, nz sdiff_subset, ?_⟩
  · rw [deg, cardA]
  · rw [deg, card_sdiff_of_subset hAT, cardT, cardA]
    omega
  · intro s hsr
    by_cases hs : s ∈ A
    · rw [zero hs, zero_mul]
    · have h : s ∈ T \ A := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hsr, mem_univ _⟩, hs⟩
      rw [zero h, mul_zero]

#print axioms rowIsolation
end Harborth.Two
