import EvenStageStart

namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
abbrev Ix := Fin 8
abbrev Mask := Ix → Ix → Bool

def Gauge (M : Mask) (S O : Finset Ix) := ∃ a b : Ix → Bool,
  ∀ i j, i ≠ j → i ∉ S → j ∉ O → M i j = (a i ^^ b j)

def Edge {ι : Type} (M : ι → Mask) (O : Finset Ix) (a b : Ix) :=
  a ≠ b ∧ ∃ k j l, j ∉ O ∧ l ∉ O ∧ a ≠ j ∧ b ≠ j ∧ a ≠ l ∧ b ≠ l ∧
    (M k a j ^^ M k b j) ≠ (M k a l ^^ M k b l)

variable {K : Type} [Field K]

def raw (u : Ix → K) (M : Mask) (Q : Fin 2 → K) (j : Ix) :=
  ∑ i, lagrangeWeight u i * u i ^ 2 * (u i + u j) * (Q 0 + u i * Q 1) * (M i j).toNat

def Kernel (u : Ix → K) (M : Mask) (O : Finset Ix) (Q : Fin 2 → K) :=
  ∃ a b : K, ∀ j, j ∉ O → raw u M Q j = a + u j * b

end
end Harborth.EvenStage.Eight
