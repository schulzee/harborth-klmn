import Even47Trim
namespace Harborth.Even47.Ordered
open Harborth.Even47.Cube Limits Finset Module LinearMap
noncomputable section
variable {a d : ℕ}

abbrev Level (a d : ℕ) := ↥(Icc 1 (min a d - 1))
abbrev Base (a d : ℕ) := (Fin (a-1) × Fin (d-1)) × (Fin (a-1) × Fin (d-1))

def col (D : B1 a d) (c : ℕ) := trim ((limitSpace D (c+4)).map left)
def row (D : B1 a d) (c : ℕ) := trim (((limitSpace D (c+4)) ⊓ ker left :
    Submodule (K a d) (Coeff (K a d) (U a d (c+4)) a d)).map right)

/-- The strip data retain the factor. Division by the fixed nonzero
polynomial is injective on the image. -/
abbrev Strips (D : B1 a d) := (c : Level a d) → ↥(col D c.val) × ↥(row D c.val)
abbrev Domain (D : B1 a d) := (Base a d → K a d) × Strips D × Strips D

theorem strip_dim (D : B1 a d) : finrank (K a d) (Strips D) =
    ∑ c ∈ Icc 1 (min a d - 1), retained D c := by
  unfold Strips
  rw [Module.finrank_pi_fintype]
  simp only [finrank_prod]
  exact sum_attach _ (retained D)

theorem domain_dim (D : B1 a d) : finrank (K a d) (Domain D) =
    (a-1)^2*(d-1)^2 + 2*(∑ c ∈ Icc 1 (min a d - 1), retained D c) := by
  unfold Domain
  rw [finrank_prod,finrank_prod,strip_dim,finrank_pi]
  simp only [Base,Fintype.card_prod,Fintype.card_fin]
  ring

#print axioms domain_dim
end
end Harborth.Even47.Ordered
