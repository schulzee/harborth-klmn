import OddTwoLateDefs
import OddTwoStarDefs

namespace Harborth.EvenStage.OddTwo.Late
open Star
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (D : Data K (2*a+1) (2*d)) (_r : Fin (2*a+1)) (c : Fin (2*d))

def Seed (D : Data K (2*a+1) (2*d)) (_r : Fin (2*a+1)) (c : Fin (2*d)) (B : Arr K a d) :=
  (∀ k t l : ℕ, k ≤ a → t < d → l ≤ a → U D c (top B) k t l = 0) ∧
  ∀ k t l : ℕ, k ≤ a → t < d → l ≤ a →
    U D c (mid B) k t l + U D c (top B) k (t+1) l +
      (∑ i, D.u i)*U D c (top B) k t l +
      (if t+1=d then U D c (top B) k d l else 0) = 0

def Boxes (D : Data K (2*a+1) (2*d)) (_r : Fin (2*a+1)) (c : Fin (2*d)) (B : Arr K a d) :=
  (∀ k t l : ℕ, k ≤ a → t < d+2 → l ≤ a+1 → U D c (top B) k t l = 0) ∧
  ∀ k t l : ℕ, k < a → t < d+1 → l ≤ a+1 → U D c (mid B) k t l = 0

end
end Harborth.EvenStage.OddTwo.Late
