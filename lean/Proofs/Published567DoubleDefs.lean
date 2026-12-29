import Published567Arms

namespace Harborth.Arc.Disks
open Harborth.Upper

/-- Two ordered cuts. The edge runs from x to y through c and then d. -/
structure DoubleArms (x y c d : Point) (S : Set Point) (r s : ℝ) where
  p : Point
  q : Point
  u : Point
  v : Point
  L : Set Point
  M : Set Point
  R : Set Point
  pq : p ≠ q
  uv : u ≠ v
  first : square c p = r^2
  second : square c q = r^2
  third : square d u = s^2
  fourth : square d v = s^2
  left : Polygon x p L
  mid : Polygon q u M
  right : Polygon v y R
  lm : Disjoint L M
  mr : Disjoint M R
  lr : Disjoint L R
  lp : ∀ z ∈ L, z ≠ p → r^2 < square c z
  mq : ∀ z ∈ M, z ≠ q → r^2 < square c z
  mu : ∀ z ∈ M, z ≠ u → s^2 < square d z
  rv : ∀ z ∈ R, z ≠ v → s^2 < square d z
  ld : ∀ z ∈ L, s^2 < square d z
  rc : ∀ z ∈ R, r^2 < square c z
  apart : Disjoint {z | square c z ≤ r^2} {z | square d z ≤ s^2}
  cover : S = ((L ∪ segment ℝ c p) ∪ (M ∪ segment ℝ c q)) ∪
    (segment ℝ d u ∪ (R ∪ segment ℝ d v))

end Harborth.Arc.Disks
