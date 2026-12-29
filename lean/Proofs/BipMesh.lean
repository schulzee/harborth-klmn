import BipDefs
import ArcPieces
namespace Harborth.Bip
open Harborth.Arc (trace)
open Harborth.Ribbon.Straight
local notation "Point" => ℝ × ℝ
open scoped Classical
noncomputable section
variable {m n N : ℕ}
abbrev Idx (m n N : ℕ) := (Fin m ⊕ Fin n) ⊕ (Edge m n × Fin N)
def idx (e : Edge m n) (i : Fin (N+1)) : Idx m n N :=
  Fin.lastCases (.inl (.inr e.2)) (fun j => .inr (e,j)) i
def head (e : Edge m n) : Idx m n N := .inl (.inl e.1)
def nodes (e : Edge m n) (i : Fin (N+2)) : Idx m n N :=
  Fin.cases (head e) (idx e) i
def part (q : Idx m n N → Point) (e : Edge m n) (i : Fin (N+1)) :=
  seg (q (nodes e i.castSucc)) (q (nodes e i.succ))

structure Mesh (D : Drawing m n) (N : ℕ) where
  positive : 0 < N
  q : Idx m n N → Point
  hx : Function.Injective (fun i => (q i).1)
  det : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Upper.det (q i) (q j) (q k) ≠ 0
  far : ∀ e d, Indep e d → Disjoint (Set.range (D.arc e)) (Set.range (D.arc d)) →
    ∀ i j, Disjoint (trace (part q e i)) (trace (part q d j))
  star : ∀ e d, e.1 = d.1 ∧ e.2 ≠ d.2 → ∀ i j, i ≠ 0 →
    Disjoint (trace (part q e i)) (trace (part q d j))
end
end Harborth.Bip
