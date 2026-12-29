import KTwoSupport

namespace Harborth.Two.Support
open Finset

variable {K : Type} [Field K] {m n : ℕ}

/-- Orient each crossing by its strictly smaller row. No orientation is
    lost because a free pair always has distinct rows. -/
theorem enumerate (L : Labels K m n) (B : Cell m n → Cell m n → Bool)
    (sym : ∀ e f, B e f = B f e)
    (valid : ∀ e f, B e f = true → Free L e f) :
    ∃ c, ∃ D : Crossings m n c, (∀ i, Free L (D.e i) (D.f i)) ∧
      (∀ e f, hits K D e f = if B e f then 1 else 0) ∧
      (∑ e, ∑ f, (if B e f then 1 else 0 : ℕ)) = 2*c := by
  let S := {p : Cell m n × Cell m n // B p.1 p.2 = true ∧ p.1.1 < p.2.1}
  let c := Fintype.card S
  let α : Fin c ≃ S := (Fintype.equivFin S).symm
  let D : Crossings m n c :=
    { e := fun i => (α i).val.1
      f := fun i => (α i).val.2
      rows := fun i => (α i).property.2.ne
      cols := fun i => (valid _ _ (α i).property.1).2.1 }
  have dir (R : Type) [AddCommMonoid R] [One R] (e f : Cell m n) :
      (∑ i, (if e = D.e i ∧ f = D.f i then 1 else 0 : R)) =
      if B e f = true ∧ e.1 < f.1 then 1 else 0 := by
    by_cases h : B e f = true ∧ e.1 < f.1
    · let p : S := ⟨(e,f), h⟩
      rw [if_pos h, sum_eq_single (α.symm p)]
      · simp [D, p]
      · intro i _ hi
        apply if_neg
        intro eq
        apply hi
        apply α.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (Prod.ext eq.1.symm eq.2.symm)
      · simp
    · rw [if_neg h]
      apply sum_eq_zero
      intro i _
      apply if_neg
      rintro ⟨rfl,rfl⟩
      exact h (α i).property
  have both (R : Type) [AddCommMonoid R] [One R] (e f : Cell m n) :
      (∑ i, ((if e = D.e i ∧ f = D.f i then 1 else 0 : R) +
         (if e = D.f i ∧ f = D.e i then 1 else 0))) =
      if B e f then 1 else 0 := by
    rw [sum_add_distrib, dir]
    simp_rw [and_comm (a := e = D.f _) (b := f = D.e _)]
    rw [dir, ← sym e f]
    by_cases h : B e f = true
    · rcases lt_or_gt_of_ne (valid e f h).1 with l|l
      · simp [h, l, l.not_gt]
      · simp [h, l, l.not_gt]
    · simp [h]
  refine ⟨c, D, fun i => valid _ _ (α i).property.1, both K, ?_⟩
  simp_rw [← both ℕ]
  rw [show (∑ e, ∑ f, ∑ i, ((if e = D.e i ∧ f = D.f i then 1 else 0 : ℕ) +
         (if e = D.f i ∧ f = D.e i then 1 else 0))) =
      ∑ i, ∑ e, ∑ f, ((if e = D.e i ∧ f = D.f i then 1 else 0 : ℕ) +
         (if e = D.f i ∧ f = D.e i then 1 else 0)) by
      rw [Finset.sum_comm (s := univ (α := Fin c))]
      exact sum_congr rfl fun _ _ => Finset.sum_comm]
  simp [sum_add_distrib, ite_and, Finset.sum_ite_irrel, two_mul, mul_two]

#print axioms enumerate
end Harborth.Two.Support
