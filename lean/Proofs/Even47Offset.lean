import Even47Coordinates

/-! Definition 7.2. Retain the grid and the parameter. Transform the offset
variables into labels. This is the direction needed for extension of scalars. -/
namespace Harborth.Even47
open IntermediateField
noncomputable section
variable {a d : ℕ} {L : Type} [Field L]

abbrev Vars (a d : ℕ) := Option (T a d ⊕ T a d)
def offset (x : Vars a d → L) : Vars a d → L
  | none => x none
  | some (.inl t) => x (some (.inl t))
  | some (.inr (.inl p)) => x none *
      (x (some (.inl (.inl p))) + x none * x (some (.inr (.inl p))))
  | some (.inr (.inr q)) =>
      (x (some (.inl (.inr q))) + x none * x (some (.inr (.inr q))))⁻¹

theorem offset_independent {k : Type} [Field k] [Algebra k L] {x : Vars a d → L}
    (hx : AlgebraicIndependent k x) : AlgebraicIndependent k (offset x) := by
  let S := adjoin k (Set.range (offset x))
  have mem (i) : offset x i ∈ S := subset_adjoin k _ (Set.mem_range_self i)
  have ep : x none ∈ S := mem none
  have hε : x none ≠ 0 := hx.ne_zero none
  have grid (t) : x (some (.inl t)) ∈ S := mem (some (.inl t))
  apply change_coordinates hx
  rintro (_|t)
  · exact ep
  rcases t with t | (p|q)
  · exact grid t
  · have h := S.div_mem (S.sub_mem (S.div_mem (mem (some (.inr (.inl p)))) ep)
      (grid (.inl p))) ep
    simp only [offset, mul_div_cancel_left₀ _ hε, add_sub_cancel_left] at h
    exact h
  · have h := S.div_mem (S.sub_mem (S.inv_mem (mem (some (.inr (.inr q)))))
      (grid (.inr q))) ep
    simp only [offset, inv_inv, add_sub_cancel_left, mul_div_cancel_left₀ _ hε] at h
    exact h

#print axioms offset_independent
end
end Harborth.Even47
