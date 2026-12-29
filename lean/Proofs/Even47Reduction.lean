import Even47Direct
import Even47Scale
import Even47Deriv

namespace Harborth.Even47
open Finset

/-- The numerical outputs still needed from §§7–10 on the complementary range.
r c is intended to be dim D_c + dim B_c. -/
def RetainedBound : Prop :=
  ∀ {a d : ℕ}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d,
    let N := max a d
    let P := Nat.clog 2 (2*N^2)
    let L := min a d - 1
    10 + 2*P < min a d →
    ∃ r : ℕ → ℕ, (∀ c ∈ Icc 1 L, sigma D (c+4) ≤ 2*r c + 2*(4+5*P+2*4)*N^2) ∧
      (a-1)^2*(d-1)^2 + 2*(∑ c ∈ Icc 1 L, r c) ≤ gridCount D

theorem oneGrid_of_retained (retained : RetainedBound) : OneGrid := by
  intro a d ha hd D
  let N := max a d
  let P := Nat.clog 2 (2*N^2)
  rcases le_or_gt (min a d) (10 + 2*P) with hs | hl
  · exact grid_direct D ha hd hs
  obtain ⟨r, cost, dim⟩ := retained ha hd D hl
  have h := ledger D ha hd (le_max_left a d) (le_max_right a d) P r cost dim
  apply h.trans
  unfold error
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  change 2 * (excess D + (44 + 10 * (P:ℤ)) * (N:ℤ)^3) ≤
    2 * (excess D + (50 + 10 * (P:ℤ)) * (N:ℤ)^3)
  gcongr; norm_num

/-- Abstract use of Proposition 4.12 on a copied drawing. N is the maximum
of the two original half-sizes. The drawing-to-table step is a premise. -/
theorem even_gap_of_tables (grid : OneGrid) (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (gap : ℤ)
    (copies : ∀ t : ℕ, 2 ≤ t → ∃ D : B1 (t*a) (t*d),
      2 * excess D - twiceSigma D ≤ 2 * (t:ℤ)^4 * gap) :
    0 ≤ gap := by
  apply remove_error (max a d)
  intro t ht
  obtain ⟨D,hD⟩ := copies t ht
  have h := grid (by nlinarith : 2 ≤ t*a) (by nlinarith : 2 ≤ t*d) D
  have hm : t * max a d = max (t*a) (t*d) := by
    rcases le_total a d with e|e
    · rw [max_eq_right e, max_eq_right (Nat.mul_le_mul_left t e)]
    · rw [max_eq_left e, max_eq_left (Nat.mul_le_mul_left t e)]
  rw [hm]
  linarith only [hD,h]

#print axioms oneGrid_of_retained
#print axioms even_gap_of_tables
#print axioms grid_direct
#print axioms vector_test
#print axioms pair_deriv
end Harborth.Even47
