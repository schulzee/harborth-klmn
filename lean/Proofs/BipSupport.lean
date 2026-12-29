import KTwoSupport

import KTwoEnum

namespace Harborth.Bip
open Harborth.Two
open Finset

variable {m n : ℕ}

def Free (e f : Cell m n) : Prop := e.1 ≠ f.1 ∧ e.2 ≠ f.2

/-- Orient each crossing by its strictly smaller row. No orientation is
    lost because a free pair always has distinct rows. -/
theorem enumerate (K : Type) [Field K] (B : Cell m n → Cell m n → Bool)
    (sym : ∀ e f, B e f = B f e)
    (valid : ∀ e f, B e f = true → Free e f) :
    ∃ c, ∃ D : Crossings m n c,
      (∀ e f, Support.hits K D e f = if B e f then 1 else 0) ∧
      (∑ e, ∑ f, (if B e f then 1 else 0 : ℕ)) = 2*c := by
  let S := {p : Cell m n × Cell m n // B p.1 p.2 = true ∧ p.1.1 < p.2.1}
  let c := Fintype.card S
  let α : Fin c ≃ S := (Fintype.equivFin S).symm
  let D : Crossings m n c :=
    { e := fun i => (α i).val.1
      f := fun i => (α i).val.2
      rows := fun i => (α i).property.2.ne
      cols := fun i => (valid _ _ (α i).property.1).2 }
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
  refine ⟨c, D, both K, ?_⟩
  simp_rw [← both ℕ]
  rw [show (∑ e, ∑ f, ∑ i, ((if e = D.e i ∧ f = D.f i then 1 else 0 : ℕ) +
         (if e = D.f i ∧ f = D.e i then 1 else 0))) =
      ∑ i, ∑ e, ∑ f, ((if e = D.e i ∧ f = D.f i then 1 else 0 : ℕ) +
         (if e = D.f i ∧ f = D.e i then 1 else 0)) by
      rw [Finset.sum_comm (s := univ (α := Fin c))]
      exact sum_congr rfl fun _ _ => Finset.sum_comm]
  simp [sum_add_distrib, ite_and, Finset.sum_ite_irrel, two_mul, mul_two]

#print axioms enumerate

/-- On the complete grid every row contributes a star. No special row or
    phantom cell has to be removed. Same-column entries vanish in the test. -/
theorem decompose {K : Type} [Field K] {c : ℕ}
    (D : Crossings m n c) (perm : Row m → Equiv.Perm (Row n)) (A R : Matrix2 K m n)
    (crossing : ∀ e f, Free e f → R e f = Support.hits K D e f)
    (order : ∀ i j k, j ≠ k → R (i,j) (i,k) = if (perm i).symm j < (perm i).symm k then 1 else 0)
    (col : ∀ i j k, A (i,j) (k,j) = 0) :
    (∑ e, ∑ f, A e f * R e f) =
      (∑ i, (A (D.e i) (D.f i) + A (D.f i) (D.e i))) +
      (∑ i, star A i (perm i)) := by
  have eq (e f : Cell m n) : A e f * R e f = A e f * Support.hits K D e f +
      (if f.1 = e.1 then
        if (perm e.1).symm e.2 < (perm e.1).symm f.2 then A e f else 0
       else 0) := by
    obtain ⟨i,j⟩ := e
    obtain ⟨k,l⟩ := f
    by_cases h : j = l
    · subst l; simp [col]
    by_cases s : i = k
    · subst k
      rw [Support.hits_same D (i,j) (i,l) rfl, order i j l h]
      simp [mul_ite]
    rw [crossing _ _ ⟨s, h⟩]
    simp [Ne.symm s]
  simp only [eq, sum_add_distrib, Support.hit_sum]
  simp [Fintype.sum_prod_type, Finset.sum_ite_irrel, Two.star]

#print axioms decompose
end Harborth.Bip
