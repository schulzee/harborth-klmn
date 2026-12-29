import ThreeOdd47ZeroFinal
import ThreeOdd47LiftTests
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

/-- R96, §5.3 with the roles of the axes exchanged. -/
theorem level_zero : ∃ A B, ZeroSpaces G A B := zero_spaces_all G (zeroTests G)

#print axioms level_zero
end
end Harborth.ThreeOdd47.Slot.Lim
