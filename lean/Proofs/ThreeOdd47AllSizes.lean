import ThreeOdd47Price
import TripSeven

namespace Harborth.ThreeOdd47
open Harborth.TripArc Harborth.MainConjecture

theorem small {l m n : ℕ} (h : min l (min m n) ≤ 7) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n :=
  exact_through_seven h

theorem all_of_price (price : SPo) {l m n : ℕ} (hl : Odd l) (hm : Odd m) (hn : Odd n) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n := by
  by_cases h : min l (min m n) ≤ 7
  · exact small h
  obtain ⟨a,rfl⟩ := hl
  obtain ⟨d,rfl⟩ := hm
  obtain ⟨v,rfl⟩ := hn
  exact exact_of_price price a d v (by omega) (by omega) (by omega)

#print axioms small
#print axioms all_of_price
end Harborth.ThreeOdd47
