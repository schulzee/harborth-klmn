import ThreeOdd47Count
import ThreeOdd47MomentHub

/-! R96 §5. Untruncated polynomials over the rational function field. -/
namespace Harborth.ThreeOdd47.Slot
open Finset MvPolynomial Harborth.BasePaper.Pencil
open Harborth.Even47 (weight)
open Harborth.ThreeOdd47.Mixed (entry)
noncomputable section
variable {a b : ℕ}

abbrev Pred := ℕ → ℕ → ℕ → ℕ → Prop
def mono (i j k l : ℕ) : Poly a b := X 0 ^ i * X 1 ^ j * X 2 ^ k * X 3 ^ l
def span (a b : ℕ) (p : Pred) : Submodule (K a b) (Poly a b) :=
  Submodule.span _ {f | ∃ i j k l, p i j k l ∧ f = mono i j k l}
def xi : Poly a b := X 0 + X 2
def eta : Poly a b := X 1 + X 3
def v : Poly a b := X 2 * X 3
def diag (f : Poly a b) : Poly a b := rename ![0,1,0,1] f
def central (a b : ℕ) := span a b fun i j k l => i < a ∧ j < b ∧ k < a ∧ l < b
def four (a b : ℕ) (r s t u : ℕ) := span a b fun i j k l =>
  i+k < r ∧ j+l < s ∧ i+l < t ∧ j+k < u

abbrev Kernel (a b : ℕ) := Grid a b → Grid a b → K a b
def wt (p : Grid a b) : K a b := weight x p.1 * weight y p.2
def fold (C : Kernel a b) : Poly a b →ₗ[K a b] K a b :=
  ∑ p, ∑ q, (wt p * wt q * C p q) • atPair p q

theorem fold_apply (C : Kernel a b) (f : Poly a b) :
    fold C f = ∑ p, ∑ q, wt p * wt q * C p q * atPair p q f := by
  simp only [fold,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

variable (B : B1 a b 1)
def rect : Kernel a b := fun p q => entry B (.inl p) (.inl q)
def spoke : Kernel a b := fun p q =>
  entry B (.inl p) (starC 0 (.inl q.1)) + entry B (.inl p) (starC 0 (.inr q.2))
def R := fold (rect B)
def M := fold (spoke B)

theorem at_mono (p q : Grid a b) (i j k l : ℕ) :
    atPair p q (mono i j k l) = x p.1 ^ i * y p.2 ^ j * x q.1 ^ k * y q.2 ^ l := by
  simp [atPair,mono]

#print axioms fold_apply
#print axioms at_mono
end
end Harborth.ThreeOdd47.Slot
