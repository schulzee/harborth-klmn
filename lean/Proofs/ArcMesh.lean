import ArcDefs
import ArcPieces
namespace Harborth.Arc
open Harborth.Two Harborth.Two.GridModel Harborth.Upper Harborth.Ribbon.Straight
open scoped Classical
noncomputable section
variable {m n N : ℕ}
abbrev Idx (m n N : ℕ) := V 2 m n ⊕ (E m n × Fin N)
def idx (e : E m n) (i : Fin (N+1)) : Idx m n N :=
  Fin.lastCases (.inl (dst e)) (fun j => .inr (e,j)) i
def head (e : E m n) : Idx m n N := .inl (src e)
def nodes (e : E m n) (i : Fin (N+2)) : Idx m n N :=
  Fin.cases (head e) (idx e) i
def part (q : Idx m n N → Point) (e : E m n) (i : Fin (N+1)) :=
  seg (q (nodes e i.castSucc)) (q (nodes e i.succ))

structure Mesh (D : Drawing m n) (N : ℕ) where
  positive : 0 < N
  q : Idx m n N → Point
  hx : Function.Injective (fun i => (q i).1)
  det : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Upper.det (q i) (q j) (q k) ≠ 0
  far : ∀ e d, free e d → Disjoint (Set.range (D.arc e)) (Set.range (D.arc d)) →
    ∀ i j, Disjoint (trace (part q e i)) (trace (part q d j))
  star : ∀ e d, siblings e d → ∀ i j, i ≠ 0 →
    Disjoint (trace (part q e i)) (trace (part q d j))
end
end Harborth.Arc
