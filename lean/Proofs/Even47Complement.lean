import Even47Rows
namespace Harborth.Even47.Compare
open Finset
noncomputable section
variable {a d : ℕ} {k : Type} [Field k] [Algebra F k] [CharP k 2]

omit [Algebra F k] [CharP k 2] in
theorem off_swap (f : A d → A d → k) :
    ∑ b, ∑ t ∈ univ.erase b, f b t = ∑ b, ∑ t ∈ univ.erase b, f t b := by
  simp only [← filter_ne',sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> grind

/- Off-diagonal complementation in a row, without any symmetry assumption
on the test f. -/
omit [CharP k 2] in
theorem complement (D : B1 a d) (u : A d → k) (r : A a) (f : A d → A d → k) :
    row D u r (fun b t => f b t + f t b) =
      ∑ b, ∑ t ∈ univ.erase b, weight u b * weight u t * f b t := by
  simp only [row,mul_add,sum_add_distrib]
  rw [off_swap (fun b t => weight u b * weight u t * Path.entry D r b r t * f t b),
    ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ne := (mem_erase.mp ht).1.symm
  have h : Path.entry D r b r t (k:=k) + Path.entry D r t r b = 1 := by
    rw [Path.entry,Path.entry,← map_add,Path.transpose_entry]
    simp [ne]
  rw [← add_mul,mul_comm (weight u t) (weight u b), ← mul_add,h,mul_one]

theorem complement_zero (D : B1 a d) (u : A d → k) (r : A a) (f : A d → A d → k)
    (h : ∑ b, ∑ t, weight u b * weight u t * f b t = 0) :
    row D u r (fun b t => f b t + f t b) = ∑ b, weight u b ^ 2 * f b b := by
  rw [complement]
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add,← sum_add_distrib]
  simp only [sq, sum_erase_add _ _ (mem_univ _)]
  exact h

#print axioms complement_zero
end
end Harborth.Even47.Compare
