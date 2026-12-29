import TwoOdd47GridBound
import TwoOdd47LiftComplete
import ThreeOdd47FirstFinal

namespace Harborth.TwoOdd47

/-- R98, Theorem 5.1 in the range used by the full parity reduction.
The two odd parts have sizes 2a+1 and 2b+1 with a,b at least two. -/
theorem singleGrid : SingleGrid :=
  grid_of_families ThreeOdd47.Slot.First.first families

#print axioms singleGrid
end Harborth.TwoOdd47
