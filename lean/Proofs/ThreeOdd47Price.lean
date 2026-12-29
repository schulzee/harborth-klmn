import ThreeOdd47Final

/-! #270. The list bound is unconditional. Only the one-grid price
inequality remains as an input for triples of odd sizes at least five. -/
namespace Harborth.ThreeOdd47
open Harborth.TripArc Harborth.MainConjecture

theorem lower_of_price (price : SPo) (a h d : ℕ)
    (ha : 2 ≤ a) (hh : 2 ≤ h) (hd : 2 ≤ d)
    (G : Drawing (2*a+1) (2*h+1) (2*d+1)) :
    H (2*a+1) (2*h+1) (2*d+1) ≤ TripArc.count G := by
  obtain ⟨B,hb⟩ := realizeTotal (by omega) (by omega) (by omega) G
  obtain ⟨Z,_,_,_,_,v,t,u,ht,hu,hs⟩ := Mixed.list_bound ha hh hd B
  exact (table_bound B v t u ha hh ht hu hs price).trans hb

theorem exact_of_price (price : SPo) (a h d : ℕ)
    (ha : 2 ≤ a) (hh : 2 ≤ h) (hd : 2 ≤ d) :
    cr (2*a+1) (2*h+1) (2*d+1) = H (2*a+1) (2*h+1) (2*d+1) ∧
    Upper.rectilinear (2*a+1) (2*h+1) (2*d+1) = H (2*a+1) (2*h+1) (2*d+1) := by
  obtain ⟨G,eq⟩ := minimum_witness (2*a+1) (2*h+1) (2*d+1)
  have low := lower_of_price price a h d ha hh hd G
  rw [eq] at low
  exact ⟨le_antisymm (cr_le_H ..) low,
    le_antisymm (Upper.rectilinear_le ..) (low.trans (cr_le_rectilinear ..))⟩

#print axioms lower_of_price
#print axioms exact_of_price
end Harborth.ThreeOdd47
