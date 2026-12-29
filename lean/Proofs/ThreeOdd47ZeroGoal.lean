import ThreeOdd47LiftZero
import ThreeOdd47Systems
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

structure ZeroSpaces (A B : Submodule (K a b) (Poly a b)) : Prop where
  size : b0 G 0 ≤ (finrank (K a b) A : ℤ) + finrank (K a b) B
  finA : FiniteDimensional (K a b) A
  finB : FiniteDimensional (K a b) B
  dimA : A ≤ span a b (fun i j s t => i < a ∧ j < b ∧ s < a ∧ t = b)
  dimB : B ≤ span a b (fun i j s t => i < a ∧ j < b ∧ s = a ∧ t < b)
  vanA : ∀ f ∈ A, ∀ E ∈ span a b (testA a b 0), M G (wz * f * E) = 0
  vanB : ∀ f ∈ B, ∀ E ∈ span a b (testB a b 0), M G (wz * f * E) = 0
  mixed : ∀ f ∈ A, ∀ g ∈ B, M G (wz * f * g) = 0
end
end Harborth.ThreeOdd47.Slot.Lim
