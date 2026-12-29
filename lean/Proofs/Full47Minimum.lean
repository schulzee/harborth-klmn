import Full47Theorems
import Published33UpperDrawing
import TripCut

namespace Harborth.Full47
open TripArc MainConjecture

/-- The unrestricted continuous model counts all meetings away from vertices,
including repeated meetings and meetings of incident edges. -/
theorem ordinary_minimum (l m n : ℕ) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    IsLeast (Set.range (@Ordinary.cost l m n)) (H l m n) := by
  obtain ⟨D,h⟩ := minimum_witness l m n
  refine ⟨⟨D.toOrdinary,?_⟩,?_⟩
  · rw [Drawing.cost_toOrdinary,h,harborth l m n hl hm hn]
  · rintro _ ⟨E,rfl⟩
    exact lower hl hm hn E

/-- Explicit six terms of the formula, with natural-number division. -/
theorem crossing_number (l m n : ℕ) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    cr l m n = z l * z m + z l * z n + z m * z n +
      z l * (m*n / 2) + z m * (l*n / 2) + z n * (l*m / 2) := by
  rw [harborth l m n hl hm hn,H]
  ac_rfl

#print axioms ordinary_minimum
#print axioms crossing_number
end Harborth.Full47
