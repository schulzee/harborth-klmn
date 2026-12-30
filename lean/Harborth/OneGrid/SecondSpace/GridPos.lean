import Harborth.OneGrid.OddSpace.LiftFrac

/-!
# One grid: the second space: GridPos
Paper: Section `sec:W2`, Proposition `prop:W2`.
Last result: `PosB`.
-/

namespace Harborth.OddPairs
open Finset Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

def kindA (a b j i : ℕ) : Pred := fun x y s t =>
  y+j ≤ b ∧ ((x+j < a ∧ s < a ∧ t = b) ∨ (x+i ≤ a ∧ s+1 = a ∧ t < b))

def kindB (a b j i : ℕ) : Pred := fun x y s t =>
  x+j ≤ a ∧ ((y+j < b ∧ t < b ∧ s = a) ∨ (y+i ≤ b ∧ t+1 = b ∧ s < a))

def box (a b j : ℕ) : Pred := fun x y s t =>
  x < a+j ∧ y < b+j ∧ s ≤ a ∧ t ≤ b

variable (G : B1 a b 1)

structure PosA (j : ℕ) (T : Tail a b) where
  high : ∀ i, j < i → T.r i = 0
  kind : ∀ i, T.e i ∈ span a b (kindA a b j i)
  N : ℕ → Poly a b
  U : ℕ → Poly a b
  start : U 0 = N 0
  step : ∀ m, U (m+1) = N (m+1) + v * U m
  tail : ∀ i, i ≤ j → U (j-i) = xi * T.r i
  bounds : ∀ m, N m ∈ span a b (fun x y s t =>
    x ≤ a+1 ∧ x+j ≤ a+1+m ∧ y+j ≤ b ∧ s ≤ a ∧ t ≤ b)
  diag : ∀ m, diagA (N m)
  test : ∀ m D, D ∈ span a b (box a b j) → diagB D → M G (U m * D) = 0
  primary : ∀ e g h, e < a+j → g < b+j → h < a →
    M G (xi * T.e j * mono e g h b) = 0

structure PosB (j : ℕ) (T : Tail a b) where
  high : ∀ i, j < i → T.r i = 0
  kind : ∀ i, T.e i ∈ span a b (kindB a b j i)
  N : ℕ → Poly a b
  U : ℕ → Poly a b
  start : U 0 = N 0
  step : ∀ m, U (m+1) = N (m+1) + v * U m
  tail : ∀ i, i ≤ j → U (j-i) = eta * T.r i
  bounds : ∀ m, N m ∈ span a b (fun x y s t =>
    y ≤ b+1 ∧ y+j ≤ b+1+m ∧ x+j ≤ a ∧ t ≤ b ∧ s ≤ a)
  diag : ∀ m, diagB (N m)
  test : ∀ m D, D ∈ span a b (box a b j) → diagA D → M G (U m * D) = 0
  primary : ∀ e g h, e < a+j → g < b+j → h < b →
    M G (eta * T.e j * mono e g a h) = 0

end
end Harborth.OddPairs
