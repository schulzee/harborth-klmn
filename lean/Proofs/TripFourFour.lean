import TripThree

/-! The two size-four parts use only three-row Condition I. The even
third part follows by deletion along all three axes. -/
namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper.Pencil

theorem four_four_odd {n : ℕ} (hn : O n) : B Good 4 4 n := by
  have i : ConditionI n 4 3 := transfer.symI (by decide) (by decide) hn
    (small_condition (by decide) (by decide) (by decide) hn)
  intro w g
  rw [H_comm_13]
  exact ruleB hn (by decide) (by decide) i i w (rev g)

theorem k44n (n : ℕ) :
    cr 4 4 n = H 4 4 n ∧ Upper.rectilinear 4 4 n = H 4 4 n := by
  by_cases lo : n ≤ 2
  · exact exact_through_two (by omega)
  by_cases odd : O n
  · exact exactOfBound drawings (by decide) (by decide) (by omega) (four_four_odd odd)
  obtain ⟨k,rfl⟩ : ∃ k, n = 2*k := ⟨n/2,by omega⟩
  apply even_transfer (a:=2) (b:=2) (c:=k) (by decide) (by decide) (by omega)
  · exact small_odd_even_bound (by decide) (by decide) (by decide) (by omega) (.inl rfl)
  · intro w g
    rw [H_comm_12]
    exact small_odd_even_bound (by decide) (by decide) (by decide) (by omega) (.inl rfl)
      w (swap g)
  · exact four_four_odd (by omega)

theorem four_four_surplus (n : ℕ) (D : Drawing 4 4 n) :
    Cut.pureExcess D ≤ Cut.excess D :=
  (harborth_iff_surplus 4 4 n).mp (k44n n).1 D

#print axioms k44n
#print axioms four_four_surplus
end Harborth.TripArc
