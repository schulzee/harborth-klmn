import StripDefs

/-! Parallel pencils. Generic sums of labels from different parts
are injective and avoid the labels of the third part. -/
namespace Harborth.BasePaper.Pencil.Strip.Parallel
open Harborth.Upper MvPolynomial
noncomputable section

theorem generic_sum (l m n : ℕ) :
    Function.Injective (fun ij : Fin l × Fin m =>
      (generic l m n).s ij.1 + (generic l m n).t ij.2) := by
  rintro ⟨i,j⟩ ⟨p,q⟩ h
  have ep : (X (.inl i) : Ring3 l m n) + X (.inr (.inl j)) =
      X (.inl p) + X (.inr (.inl q)) := by
    apply IsFractionRing.injective (Ring3 l m n) (Field3 l m n)
    rw [map_add,map_add]
    exact h
  have same : i = p := by
    by_contra ne
    have := congrArg (eval fun v : V l m n => if v = .inl i then (1 : ZMod 2) else 0) ep
    simp [Ne.symm ne] at this
  subst p
  exact Prod.ext rfl ((generic l m n).ht (add_left_cancel
    (show (generic l m n).s i + _ = _ from h)))

theorem generic_sum_ne (l m n : ℕ) (i : Fin l) (j : Fin m) (k : Fin n) :
    (generic l m n).s i + (generic l m n).t j ≠ (generic l m n).w k := by
  intro h
  have ep : (X (.inl i) : Ring3 l m n) + X (.inr (.inl j)) = X (.inr (.inr k)) := by
    apply IsFractionRing.injective (Ring3 l m n) (Field3 l m n)
    rw [map_add]
    exact h
  have := congrArg (eval fun v : V l m n => if v = .inl i then (1 : ZMod 2) else 0) ep
  simp at this

variable {K : Type} [Field K] {l m n : ℕ}

lemma star_inc_injective (k : Fin n) : Function.Injective (@starC l m n k) := by
  rintro (i|j) (p|q) h <;> simp [starC] at h ⊢ <;> exact h

lemma on_star (k : Fin n) (F : Edge l m n → Edge l m n → K)
    (support : ∀ e d, F e d ≠ 0 → ∃ p q, e = starC k p ∧ d = starC k q) :
    (∑ i, ∑ j, F (starC k i) (starC k j)) = ∑ e, ∑ d, F e d := by
  apply Fintype.sum_of_injective (starC k) (star_inc_injective k)
  · intro e he
    refine Finset.sum_eq_zero fun d _ => ?_
    by_contra nz
    obtain ⟨p,q,rfl,rfl⟩ := support e d nz
    exact he ⟨p,rfl⟩
  intro i
  apply Fintype.sum_of_injective (starC k) (star_inc_injective k)
  · intro d hd
    by_contra nz
    obtain ⟨p,q,_,rfl⟩ := support _ d nz
    exact hd ⟨q,rfl⟩
  intro j
  rfl

#print axioms on_star
#print axioms generic_sum
#print axioms generic_sum_ne
end
end Harborth.BasePaper.Pencil.Strip.Parallel
