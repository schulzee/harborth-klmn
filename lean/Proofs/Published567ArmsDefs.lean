import Published567Split
namespace Harborth.Arc.Disks
open Harborth.Upper

structure ArmsAt (x y c : Point) (S : Set Point) (r : ℝ) where
  p : Point
  q : Point
  L : Set Point
  R : Set Point
  distinct : p ≠ q
  first : square c p = r^2
  second : square c q = r^2
  left : Polygon x p L
  right : Polygon q y R
  apart : Disjoint L R
  before : ∀ z ∈ L, z ≠ p → r^2 < square c z
  after : ∀ z ∈ R, z ≠ q → r^2 < square c z
  cover : S = (L ∪ segment ℝ c p) ∪ (R ∪ segment ℝ c q)

end Harborth.Arc.Disks
