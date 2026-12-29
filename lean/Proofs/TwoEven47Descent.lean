import TwoEven47DescentStep
import TwoEven47DivisionFinal

namespace Harborth.TwoEven47.Inject
open Harborth.Even47
variable {a b : ℕ}

theorem prepared_zero (ha : 2 ≤ a) (hb : 2 ≤ b) {G : B1 a b} {J : Poly a b}
    (h : Prepared G J) : J = 0 :=
  prepared_zero_of (fun ha hb h => first ha hb h) ha hb h

#print axioms prepared_zero
end Harborth.TwoEven47.Inject
