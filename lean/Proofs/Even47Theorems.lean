import Even47OneGrid
import TwoEven47Final

namespace Harborth.Even47

/-- Theorem 1 of the frozen even-parts paper. -/
theorem even_parts : Parity.T1 := (paper_of_bridge TwoEven47.grid_bridge).1

/-- Theorem 2, including the limit as the largest part tends to infinity. -/
theorem all_sizes : Parity.T2 := (paper_of_bridge TwoEven47.grid_bridge).2

#print axioms even_parts
#print axioms all_sizes
#print axioms one_grid
end Harborth.Even47
