import TripSeven

namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper.Pencil

theorem seven_bound (m n : ℕ) : B Good 7 m n := by
  rintro w ⟨D,rfl⟩
  exact (k7mn m n).1.ge.trans (cr_le_count D)

theorem eight_eight_odd {n : ℕ} (hn : O n) : B Good 8 8 n := by
  have i : ConditionI n 8 7 := transfer.symI (by decide) (by decide) hn
    (seven_condition (by decide) hn)
  exact r concrete_model (ruleB hn (by decide) (by decide) i i)

theorem k88n (n : ℕ) :
    cr 8 8 n = H 8 8 n ∧ Upper.rectilinear 8 8 n = H 8 8 n := by
  by_cases lo : n ≤ 7
  · exact exact_through_seven (by omega)
  apply exactOfBound drawings (by decide) (by decide) (by omega)
  by_cases odd : O n
  · exact eight_eight_odd odd
  exact d concrete_model (by decide) (by decide) (by constructor <;> omega)
    (seven_bound 8 _) (s concrete_model (seven_bound 8 _)) (eight_eight_odd (by omega))

theorem eight_eight_surplus (n : ℕ) (D : Drawing 8 8 n) :
    Cut.pureExcess D ≤ Cut.excess D :=
  (harborth_iff_surplus 8 8 n).mp (k88n n).1 D

#print axioms k88n
#print axioms eight_eight_surplus
end Harborth.TripArc
