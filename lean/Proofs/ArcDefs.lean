import KTwoDrawing
import Mathlib
namespace Harborth.Arc
open Harborth.Two Harborth.Two.GridModel Harborth.Two.Support Harborth.Upper
open scoped Classical
noncomputable section
variable {m n : ℕ}
abbrev E (m n : ℕ) := Cell m n
abbrev realEdge (e : E m n) := live (lab m n) e
abbrev free (e d : E m n) := Free (lab m n) e d
def siblings (e d : E m n) := ∃ (i : Fin m) (j k : Row n),
  j ≠ k ∧ e = (ordinary i,j) ∧ d = (ordinary i,k)

structure Drawing (m n : ℕ) where
  pos : Place 2 m n
  inj : Function.Injective pos
  arc : E m n → unitInterval → Point
  cont : ∀ e, Continuous (arc e)
  simple : ∀ e, realEdge e → Function.Injective (arc e)
  start : ∀ e, arc e 0 = pos (src e)
  finish : ∀ e, arc e 1 = pos (dst e)
  noVertex : ∀ e, realEdge e → ∀ v, v ≠ src e → v ≠ dst e → pos v ∉ Set.range (arc e)
  incident : ∀ e d, realEdge e → realEdge d → e ≠ d → ¬free e d →
    ∀ z, z ∈ Set.range (arc e) → z ∈ Set.range (arc d) → z = pos (src e) ∨ z = pos (dst e)
  once : ∀ e d, free e d → (Set.range (arc e) ∩ Set.range (arc d)).Subsingleton
  noTriple : ∀ e d g, free e d → free d g → free e g →
    ∀ z, z ∈ Set.range (arc e) → z ∈ Set.range (arc d) → z ∉ Set.range (arc g)

def hits (D : Drawing m n) (e d : E m n) :=
  free e d ∧ ¬ Disjoint (Set.range (D.arc e)) (Set.range (D.arc d))

def count (D : Drawing m n) : ℕ :=
  (∑ e, ∑ d, if hits D e d then 1 else 0) / 2

def cr (m n : ℕ) := sInf (Set.range (@count m n))
end
end Harborth.Arc
