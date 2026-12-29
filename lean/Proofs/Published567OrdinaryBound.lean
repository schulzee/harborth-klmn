import Published567Normalization
import TripHeadlineAll
namespace Harborth.TripArc.Ordinary
open Harborth.Arc.Disks Harborth.MainConjecture

theorem fixed_lower {l m n : ℕ} (D : Ordinary l m n)
    (axis : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, Nonempty (Axis (D.arc e) (D.arc d) z))
    (small : min l (min m n) ≤ 7) : H l m n ≤ D.cost := by
  rw [← (Headline.minima small).1]
  exact D.cr_le_cost axis

#print axioms fixed_lower
end Harborth.TripArc.Ordinary
