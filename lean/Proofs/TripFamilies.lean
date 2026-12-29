import TripFourFour
import PencilModel

/-! Family consequences for actual good drawings, independent of the
small-instance optimization certificates. -/
namespace Harborth.TripArc
open Harborth.MainConjecture Harborth.BasePaper.Pencil

theorem ruleC : RuleC := concrete_model.c

theorem k3mn (m n : ℕ) :
    cr 3 m n = H 3 m n ∧ Upper.rectilinear 3 m n = H 3 m n :=
  k3mn_of_c ruleC m n

theorem exact_through_three {l m n : ℕ} (h : min l (min m n) ≤ 3) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n :=
  exact_through_three_of_c ruleC h

theorem k33n (n : ℕ) :
    cr 3 3 n = H 3 3 n ∧ Upper.rectilinear 3 3 n = H 3 3 n := k3mn 3 n

theorem bridge25 (n : ℕ) :
    cr 2 5 n = H 2 5 n ∧ cr 3 4 n = H 3 4 n ∧ cr 3 5 5 = 92 ∧
    Upper.rectilinear 3 5 5 = 92 := by
  refine ⟨(exact_through_two (l:=2) (m:=5) (n:=n) (by omega)).1,(k3mn 4 n).1,?_⟩
  simpa only [show H 3 5 5 = 92 by decide] using k3mn 5 5

theorem horizon_values :
    cr 4 4 4 = 60 ∧ cr 4 4 5 = 92 ∧ cr 4 4 6 = 124 ∧
    cr 4 4 7 = 168 ∧ cr 4 4 8 = 212 ∧ cr 4 4 9 = 268 ∧ cr 4 4 10 = 324 := by
  simp only [fun n => (k44n n).1]
  decide

#print axioms ruleC
#print axioms k3mn
#print axioms exact_through_three
#print axioms k33n
#print axioms bridge25
#print axioms horizon_values
end Harborth.TripArc
