import UpperSweep

/-! Continuous good drawings of complete tripartite graphs in the real plane.
    Each edge has the cyclic orientation fixed by Upper.ends. Independent
    edges meet at most once, and every such meeting counts as a crossing. -/
namespace Harborth.TripArc
open Harborth.Upper
open scoped Classical
noncomputable section
variable {l m n : ℕ}

structure Drawing (l m n : ℕ) where
  pos : Place l m n
  inj : Function.Injective pos
  arc : Edge l m n → unitInterval → Point
  cont : ∀ e, Continuous (arc e)
  simple : ∀ e, Function.Injective (arc e)
  start : ∀ e, arc e 0 = pos (ends e).1
  finish : ∀ e, arc e 1 = pos (ends e).2
  noVertex : ∀ e v, v ≠ (ends e).1 → v ≠ (ends e).2 → pos v ∉ Set.range (arc e)
  incident : ∀ e d, e ≠ d → ¬Separate e d →
    ∀ z, z ∈ Set.range (arc e) → z ∈ Set.range (arc d) →
      z = pos (ends e).1 ∨ z = pos (ends e).2
  once : ∀ e d, Separate e d → (Set.range (arc e) ∩ Set.range (arc d)).Subsingleton
  noTriple : ∀ e d g, Separate e d → Separate d g → Separate e g →
    ∀ z, z ∈ Set.range (arc e) → z ∈ Set.range (arc d) → z ∉ Set.range (arc g)

def hits (D : Drawing l m n) (e d : Edge l m n) :=
  Separate e d ∧ ¬ Disjoint (Set.range (D.arc e)) (Set.range (D.arc d))

def count (D : Drawing l m n) : ℕ :=
  (∑ e, ∑ d, if hits D e d then 1 else 0) / 2

def cr (l m n : ℕ) := sInf (Set.range (@count l m n))

theorem cr_le_count (D : Drawing l m n) : cr l m n ≤ count D :=
  Nat.sInf_le (Set.mem_range_self D)

end
end Harborth.TripArc
