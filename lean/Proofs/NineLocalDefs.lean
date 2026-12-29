import NineMatchDefs
namespace Harborth.EvenStage.Nine
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {q : ℕ}
def raw (u : Ix → K) (M : Mask) (δ : ℕ) (Q : Fin q → K) (r : Fin 2) (j : Ix) :=
  ∑ i, lagrangeWeight u i * u i ^ (δ+r.val) * (u i + u j) *
    (∑ e, Q e * u i ^ e.val) * (M i j).toNat
def Kernel (u : Ix → K) (M : Mask) (O : Finset Ix) (δ : ℕ) (Q : Fin q → K) :=
  ∀ r : Fin 2, ∃ a b : K, ∀ j, j ∉ O → raw u M δ Q r j = a + u j * b
end
end Harborth.EvenStage.Nine
