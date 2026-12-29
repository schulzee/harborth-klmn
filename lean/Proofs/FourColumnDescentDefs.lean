import EvenStagePath
namespace Harborth.FourColumn
open Harborth.Paper1 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {n : ℕ}

def L (s : Fin n → K) (u : Fin 4 → K) (R : Pairing K n 4) (k : Fin 4)
    (A : Fin n → Fin 4 → Fin n → K) (q e h : ℕ) :=
  ∑ j, lagrangeWeight u j * u j ^ q * ∑ r, ∑ t,
    lagrangeWeight s r * lagrangeWeight s t * R r k t j *
      A r j t * s r ^ e * s t ^ h

def Step2 (a : ℕ) (s : Fin n → K) (u : Fin 4 → K) (R : Pairing K n 4) (k : Fin 4)
    (H : Fin n → Fin n → K) (J₁ : Fin n → Fin 4 → Fin n → K) :=
  (∀ q e h, q ≤ 2 → e < a → h < a → L s u R k (fun r _ t => H r t) q e h = 0) ∧
  (∀ q e h, q ≤ 1 → e < a → h < a → L s u R k J₁ q e h = 0)
end
end Harborth.FourColumn
