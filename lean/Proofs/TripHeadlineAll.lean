import TripHeadlineModels
import TripHeadlineEmpty

namespace Harborth.TripArc.Headline
open Harborth.MainConjecture
variable {l m n : ℕ}

/-- The three models have a common optimum, attained at the same placement. -/
theorem all_models (small : min l (min m n) ≤ 7) : AllModels l m n := by
  by_cases empty : l = 0 ∨ m = 0 ∨ n = 0
  · exact all_of_ordinary small (BasePaper.ordinary_empty empty)
  exact positive (by omega) (by omega) (by omega) small

theorem minima (small : min l (min m n) ≤ 7) :
    cr l m n = H l m n ∧ BasePaper.ordinary l m n = H l m n ∧
    Upper.rectilinear l m n = H l m n := by
  have h := all_models small
  exact ⟨h.1.1, h.2.1, h.1.2.1⟩

theorem fixed (l m n : ℕ) (h : 2 ≤ l ∧ l ≤ 7) : AllModels l m n :=
  all_models (by omega)

#print axioms all_models
#print axioms minima
#print axioms fixed
end Harborth.TripArc.Headline
