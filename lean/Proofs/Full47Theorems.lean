import Full47Odd
import TwoEven47Complete

namespace Harborth.Full47
open TripArc MainConjecture

/-- All positive complete tripartite graphs, in all four parity classes. -/
theorem formula : Formula := of_exact_grid TwoEven47.exact_grid

theorem lower {l m n : ℕ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (D : Ordinary l m n) : H l m n ≤ D.cost :=
  (formula l m n hl hm hn).1 D

theorem harborth (l m n : ℕ) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    cr l m n = H l m n :=
  (formula l m n hl hm hn).2.1

theorem rectilinear (l m n : ℕ) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    Upper.rectilinear l m n = H l m n :=
  (formula l m n hl hm hn).2.2

#print axioms formula
#print axioms lower
#print axioms harborth
#print axioms rectilinear
end Harborth.Full47
