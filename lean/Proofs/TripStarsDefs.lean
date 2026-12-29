import TripApprox

namespace Harborth.TripArc
open Harborth.MainConjecture Harborth.Upper Harborth.Ribbon Harborth.Ribbon.Straight
open scoped Classical
noncomputable section

structure Stars (l m n : ℕ) where
  pos : Place l m n
  inj : Function.Injective pos
  pieces : V l m n → V l m n → List Segment
  rev : ∀ a b, color a ≠ color b → pieces b a = (pieces a b).reverse
  path : ∀ a b, color a ≠ color b → Walk (pos a) (pos b) (pieces a b)
  regular : ∀ a b c d, color a ≠ color b → color c ≠ color d →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∀ s ∈ pieces a b, ∀ t ∈ pieces c d, Segment.Separate s t
  clean : ∀ a b c, color a ≠ color b → color a ≠ color c → b ≠ c →
    number (pieces a b) (pieces a c) = 0
  order : V l m n → V l m n → ℕ ×ₗ ℝ
  distinct : ∀ a b c, color a ≠ color b → color a ≠ color c → b ≠ c → order a b ≠ order a c
  spokes : ∀ a b c, color a ≠ color b → color a ≠ color c → b ≠ c →
    Pair (pieces a b) (pieces a c) (decide (order a b < order a c))

namespace Stars
variable {l m n : ℕ}
def pathOf (P : Stars l m n) (e : Edge l m n) := P.pieces (ends e).1 (ends e).2
def wt (P : Stars l m n) (e d : Edge l m n) := if Upper.Separate e d then number (P.pathOf e) (P.pathOf d) % 2 else 0
def cr (P : Stars l m n) := (∑ e, ∑ d, P.wt e d) / 2

end Stars
end
end Harborth.TripArc
