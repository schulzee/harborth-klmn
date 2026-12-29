import TwoEven47BridgePack
import TwoEven47SymPrepare
import TwoEven47SumPrepare
import TwoEven47Descent

namespace Harborth.TwoEven47
open Even47 Inject

theorem unique_grid : Positive.Uniqueness := by
  intro a b G F ha hb tests J hj hv di
  obtain ⟨D,U,V,X,Y,h,e⟩ := as_polynomial F ha hb tests hj hv di
  have eq := prepared_zero ha hb (sum_prepared ha hb h)
  have sym : rev D = D := by
    have hh := congrArg (D + ·) eq
    rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add,add_zero] at hh
    exact hh
  have z := prepared_zero ha hb (symmetric_prepared ha hb h sym)
  rw [← e,z,map_zero]

theorem exact_grid : ExactGrid := Positive.exact_of_unique unique_grid

#print axioms unique_grid
#print axioms exact_grid
end Harborth.TwoEven47
