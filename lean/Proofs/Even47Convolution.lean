import Even47Propagation

namespace Harborth.Even47.Compare
open Finset
variable {k : Type} [CommSemiring k]

/-- The binomial convolution follows from uniqueness of propagation.
This avoids rearranging the triangular double sum. -/
theorem compose (f : ℕ → ℕ → k) (m t n q : ℕ) :
    paths (paths f t) m n q = paths f (t+m+1) n q := by
  symm
  apply propagation (paths f t) (fun l => paths f (t+l+1)) m n q
  · intros; simp [paths]
  · intro b g _ _
    rw [Nat.add_zero,next,add_comm]
  · intro l b g _ _ _
    rw [← Nat.add_assoc t l 1,next]

/-- The p>d condition gives b<c−j, and the inner argument is p−d.
At each visit the local exponent p′−1 is d plus the first argument of f. -/
theorem vertical_sum (f : ℕ → ℕ → k) (c j q : ℕ) (hj : 1 ≤ j) :
    (∑ b ∈ range (c-j), ((j-1+b).choose (j-1) : k) *
      paths f (j-1) (c-1-j-b) (q+b)) =
    ∑ g ∈ range (c-2*j), ((2*j-1+g).choose (2*j-1) : k) *
      f (c-1-2*j-g) (q+g) := by
  have e := compose f (j-1) (j-1) (c-1) q
  rw [show j-1+(j-1)+1 = 2*j-1 by omega] at e
  simp only [paths] at e
  simp only [show c-1-(j-1)=c-j by omega,show c-j-1=c-1-j by omega,
    show c-1-(2*j-1)=c-2*j by omega,show c-2*j-1=c-1-2*j by omega] at e
  simpa only [paths] using e

/-- Read the coefficient of the Laurent expansion with the paper's
binomial convention. This also covers the empty range c ≤ 2j. -/
theorem vertical_coeff (f : ℕ → ℕ → k) (c j q : ℕ) (hj : 1 ≤ j) :
    (∑ b ∈ range (c-j), ((j-1+b).choose b : k) *
      paths f (j-1) (c-1-j-b) (q+b)) =
    ∑ g ∈ range (c-2*j), ((2*j-1+g).choose g : k) *
      f (c-1-2*j-g) (q+g) := by
  simpa only [Nat.choose_symm_add] using vertical_sum f c j q hj

#print axioms compose
#print axioms vertical_coeff
end Harborth.Even47.Compare
