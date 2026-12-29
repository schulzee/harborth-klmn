import ThreeOdd47ZeroGoal
import ThreeOdd47Raw

namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

variable (G : B1 a b 1)

def kindA (a b j i : ℕ) : Pred := fun x y s t =>
  y+j < b ∧ ((x+j < a ∧ s < a ∧ t = b) ∨ (x+i ≤ a ∧ s+1 = a ∧ t < b))

def diagA (D : Poly a b) := ∀ p q t, atPair (p,q) (p,t) D = 0
def boxA (a b j : ℕ) : Pred := fun x y s t =>
  x < a+j ∧ y ≤ b+j ∧ s ≤ a ∧ t ≤ b

def kindB (a b j i : ℕ) : Pred := fun x y s t =>
  x+j < a ∧ ((y+j < b ∧ t < b ∧ s = a) ∨ (y+i ≤ b ∧ t+1 = b ∧ s < a))

def diagB (D : Poly a b) := ∀ p q s, atPair (p,q) (s,q) D = 0
def boxB (a b j : ℕ) : Pred := fun x y s t =>
  y < b+j ∧ x ≤ a+j ∧ t ≤ b ∧ s ≤ a

structure PosA (j : ℕ) (T : Tail a b) where
  high : ∀ i, j < i → T.r i = 0
  kind : ∀ i, T.e i ∈ span a b (kindA a b j i)
  N : ℕ → Poly a b
  U : ℕ → Poly a b
  start : U 0 = N 0
  step : ∀ m, U (m+1) = N (m+1) + v * U m
  tail : ∀ i, i ≤ j → U (j-i) = xi * T.r i
  bounds : ∀ m, N m ∈ span a b (fun x y s t =>
    x ≤ a+1 ∧ x+j ≤ a+1+m ∧ y+j < b ∧ s ≤ a ∧ t ≤ b)
  diag : ∀ m, diagA (N m)
  test : ∀ m D, D ∈ span a b (boxA a b j) → diagB D → M G (U m * D) = 0

structure PosB (j : ℕ) (T : Tail a b) where
  high : ∀ i, j < i → T.r i = 0
  kind : ∀ i, T.e i ∈ span a b (kindB a b j i)
  N : ℕ → Poly a b
  U : ℕ → Poly a b
  start : U 0 = N 0
  step : ∀ m, U (m+1) = N (m+1) + v * U m
  tail : ∀ i, i ≤ j → U (j-i) = eta * T.r i
  bounds : ∀ m, N m ∈ span a b (fun x y s t =>
    y ≤ b+1 ∧ y+j ≤ b+1+m ∧ x+j < a ∧ t ≤ b ∧ s ≤ a)
  diag : ∀ m, diagB (N m)
  test : ∀ m D, D ∈ span a b (boxB a b j) → diagA D → M G (U m * D) = 0

structure PosFamilies where
  A : ∀ j, Fin (qA G 0 j) → Tail a b
  B : ∀ j, Fin (qB G 0 j) → Tail a b
  posA : ∀ j, 1 ≤ j → ∀ k, PosA G j (A j k)
  posB : ∀ j, 1 ≤ j → ∀ k, PosB G j (B j k)
  indA : ∀ j, 1 ≤ j → LinearIndependent (K a b) (fun k => (A j k).e j)
  indB : ∀ j, 1 ≤ j → LinearIndependent (K a b) (fun k => (B j k).e j)

end
end Harborth.ThreeOdd47.Slot.Lim
