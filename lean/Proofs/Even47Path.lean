import Even47Triangle
namespace Harborth.Even47.Path
open Finset
noncomputable section
variable {a d : ℕ} {k : Type} [Field k] [Algebra F k]

abbrev Grid (k : Type) (a d : ℕ) := A a → A d → k
def cycle (y : Grid k a d) :=
  (∀ r, ∑ q, y r q = 0) ∧ (∀ q, ∑ r, y r q = 0)

def applyGrid (y f : Grid k a d) := ∑ r, ∑ q, y r q * f r q

omit [Algebra F k] in
theorem separated {y : Grid k a d} (hy : cycle y) (g : A a → k) (h : A d → k) :
    applyGrid y (fun r q => g r + h q) = 0 := by
  simp only [applyGrid,mul_add,sum_add_distrib]
  rw [sum_comm (f := fun r q => y r q * h q)]
  simp only [← sum_mul,hy.1,hy.2,zero_mul,sum_const_zero,add_zero]

def entry (D : B1 a d) (p : A a) (i : A d) (r : A a) (q : A d) : k :=
  algebraMap F k (D.R (.inl (p,i)) (.inl (r,q)))

def via (D : B1 a d) (p : A a) (i : A d) (r : A a) (q : A d) : k :=
  algebraMap F k (D.R (.inr (.inl p)) (.inl (r,q))) +
  algebraMap F k (D.R (.inr (.inr i)) (.inl (r,q)))

omit [Algebra F k] in
theorem add_grid (y f g : Grid k a d) :
    applyGrid y (fun r q => f r q + g r q) = applyGrid y f + applyGrid y g := by
  simp only [applyGrid,mul_add,sum_add_distrib]

theorem replace [CharP k 2] (D : B1 a d) (p : A a) (i : A d)
    {y : Grid k a d} (hy : cycle y) :
    applyGrid y (entry D p i) = applyGrid y (via D p i) := by
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add, ← add_grid]
  have eq (r : A a) (q : A d) :
      entry D p i r q + via D p i r q (k:=k) =
      algebraMap F k (deviation D p i (.inr (.inl r))) +
      algebraMap F k (deviation D p i (.inr (.inr q))) := by
    rw [← map_add, ← path_deviation]
    simp only [entry,via,deviation,map_add,add_assoc]
  simp_rw [eq]
  exact separated hy _ _

theorem transpose_entry (D : B1 a d) (p r : A a) (i q : A d) :
    D.R (.inl (p,i)) (.inl (r,q)) + D.R (.inl (r,q)) (.inl (p,i)) =
      (if p = r then 1 else 0) + (if i = q then 1 else 0) := by
  by_cases hp : p = r <;> by_cases hi : i = q
  · subst r; subst q; simp [CharTwo.add_self_eq_zero]
  · subst r; rw [D.incident _ _ (by simp [hi]) (by simp [ends])]
    simp [hi]
  · subst q; rw [D.incident _ _ (by simp [hp]) (by simp [ends])]
    simp [hp]
  · rw [D.separate _ _ (by simp [ends,Ne.symm hp,Ne.symm hi]),CharTwo.add_self_eq_zero]
    simp [hp,hi]

theorem reverse [CharP k 2] (D : B1 a d) (p : A a) (i : A d)
    {y : Grid k a d} (hy : cycle y) :
    applyGrid y (fun r q => entry D r q p i) = applyGrid y (entry D p i) := by
  symm
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add, ← add_grid]
  simp only [entry, ← map_add, transpose_entry]
  simp only [map_add]
  exact separated hy (fun r => algebraMap F k (if p = r then 1 else 0))
    (fun q => algebraMap F k (if i = q then 1 else 0))

#print axioms replace
#print axioms reverse
end
end Harborth.Even47.Path
