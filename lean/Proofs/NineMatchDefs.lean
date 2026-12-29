import EvenStageStart

namespace Harborth.EvenStage.Nine
open Harborth.Paper1 Finset
noncomputable section
abbrev Ix := Fin 9
abbrev Mask := Ix → Ix → Bool

def Gauge (M : Mask) (S O : Finset Ix) := ∃ a b : Ix → Bool,
  ∀ i j, i ≠ j → i ∉ S → j ∉ O → M i j = (a i ^^ b j)

def Edge {ι : Type} (M : ι → Mask) (O : Finset Ix) (a b : Ix) :=
  a ≠ b ∧ ∃ k j l, j ∉ O ∧ l ∉ O ∧ a ≠ j ∧ b ≠ j ∧ a ≠ l ∧ b ≠ l ∧
    (M k a j ^^ M k b j) ≠ (M k a l ^^ M k b l)

end
end Harborth.EvenStage.Nine
