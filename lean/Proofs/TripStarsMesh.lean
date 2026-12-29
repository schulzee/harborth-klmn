import TripStarsTail
import ArcPieces
namespace Harborth.TripArc.Dart
open Harborth.Arc (trace)
open Harborth.Ribbon.Straight
local notation "Point" => ℝ × ℝ
open scoped Classical
noncomputable section
variable {l m n N : ℕ}
abbrev Idx (l m n N : ℕ) := (Upper.V l m n ⊕ Upper.Edge l m n) ⊕ (H l m n × Fin N)
def idx (e : H l m n) (i : Fin (N+1)) : Idx l m n N :=
  Fin.lastCases (.inl (.inr (edge e))) (fun j => .inr (e,j)) i
def head (e : H l m n) : Idx l m n N := .inl (.inl (src e))
def nodes (e : H l m n) (i : Fin (N+2)) : Idx l m n N :=
  Fin.cases (head e) (idx e) i
def part (q : Idx l m n N → Point) (e : H l m n) (i : Fin (N+1)) :=
  seg (q (nodes e i.castSucc)) (q (nodes e i.succ))

structure Mesh (D : Drawing l m n) (N : ℕ) where
  positive : 0 < N
  q : Idx l m n N → Point
  hx : Function.Injective (fun i => (q i).1)
  det : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Upper.det (q i) (q j) (q k) ≠ 0
  far : ∀ e d, Disjoint (Set.range (half D e)) (Set.range (half D d)) →
    ∀ i j, Disjoint (trace (part q e i)) (trace (part q d j))
  star : ∀ e d, siblings e d → ∀ i j, i ≠ 0 →
    Disjoint (trace (part q e i)) (trace (part q d j))
end
end Harborth.TripArc.Dart
