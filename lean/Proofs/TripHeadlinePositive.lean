import TripTen
import BaseConcrete

/-! Apply the same parity and deletion rules to the paper's PL model.
No identification of PL drawings with continuous good arcs is used. -/
namespace Harborth.BasePaper
open Harborth.Chain Harborth.MainConjecture Pencil

theorem ordinary_positive (P : Projective ConditionI) {l m n : ℕ}
    (a : 0 < l) (b : 0 < m) (c : 0 < n) (small : min l (min m n) ≤ 7) :
    ordinary l m n = H l m n := by
  let M := P.geometry.model
  have A := base M TripArc.small_inputs two
  have bound {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x ≤ 7) :
      B Good x y z := by
    rcases show x ≤ 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 by omega with low|rfl|rfl|rfl
    · exact A.low hx hy hz low
    · exact Chain.five M TripArc.v110 A hy hz
    · exact Chain.six M TripArc.v110 A hy hz
    · exact Chain.seven M TripArc.v110 A hy hz
  suffices B Good l m n from (exactOfBound drawings a b c this).1
  rcases show l ≤ 7 ∨ m ≤ 7 ∨ n ≤ 7 by omega with left|mid|right
  · exact bound a b c left
  · exact s M (bound b a c mid)
  · exact r M (bound c b a right)

#print axioms ordinary_positive
end Harborth.BasePaper
