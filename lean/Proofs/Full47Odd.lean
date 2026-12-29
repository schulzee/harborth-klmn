import Full47Reduction
import ThreeOdd47FirstFinal
import TwoOdd47GridFinal
import TwoOdd47Paired

namespace Harborth.Full47
open TripArc MainConjecture

theorem three_odd {l m n : ℕ} (hl : Odd l) (hm : Odd m) (hn : Odd n) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n :=
  ThreeOdd47.all_of_price (odd_price ThreeOdd47.Slot.First.first) hl hm hn

theorem mixed_large : Mixed := TwoOdd47.mixed TwoOdd47.pairBound TwoOdd47.singleGrid

theorem two_odd {l m n : ℕ} (hl : Odd l) (hm : Odd m) (hn : Even n) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n := by
  by_cases sm : min l (min m n) ≤ 7
  · exact ThreeOdd47.small sm
  obtain ⟨a,rfl⟩ := hl
  obtain ⟨b,rfl⟩ := hm
  obtain ⟨d,rfl⟩ := hn
  rw [← two_mul]
  have h := mixed_large a b d (by omega) (by omega) (by omega)
  exact ⟨h,le_antisymm (Upper.rectilinear_le ..) (h ▸ cr_le_rectilinear ..)⟩

theorem of_exact_grid (two : TwoEven47.ExactGrid) : Formula :=
  assemble two (odd_price ThreeOdd47.Slot.First.first) mixed_large

#print axioms three_odd
#print axioms two_odd
#print axioms of_exact_grid
end Harborth.Full47
