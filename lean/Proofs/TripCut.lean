import TripCutCount
import TripArcUpper

/-! The three merged cuts and three two-part subgraphs of an actual
continuous good drawing. This establishes the arithmetic part of the
three-cut surplus approach (idea-winding), without the winding conjecture. -/
namespace Harborth.TripArc
open Harborth.MainConjecture
open scoped Classical
noncomputable section
variable {l m n : ℕ}

namespace Cut
variable (D : Drawing l m n)

def target (l m n : ℕ) := Z l (m+n) + Z m (l+n) + Z n (l+m)
def pureTarget (l m n : ℕ) := Z l m + Z m n + Z n l

theorem cut_lower : target l m n ≤ cutCount D := by
  have ha := lower cutA D
  have hb := lower cutB D
  have hc := lower cutC D
  rw [show Z m (n+l) = Z m (l+n) by rw [Nat.add_comm n l]] at hb
  exact Nat.add_le_add (Nat.add_le_add ha hb) hc

theorem pure_lower : pureTarget l m n ≤ pureCount D :=
  Nat.add_le_add (Nat.add_le_add (lower ab D) (lower bc D)) (lower ca D)

theorem twice_lower : target l m n ≤ 2 * count D := by
  have := cut_lower D
  have := identity D
  have := pure_le D
  omega

/-- Each merged cut is edge-disjoint from the block omitted by the cut.
The counts do not include the crossings between these two subdrawings. -/
theorem disjoint_lower :
    Z l (m+n) + Z m n ≤ count D ∧
    Z m (n+l) + Z n l ≤ count D ∧
    Z n (l+m) + Z l m ≤ count D := by
  have h := decompose D
  have i := double D ab
  have j := double D bc
  have k := double D ca
  have x := expand D ab ca cutA sumA
  have y := expand D bc ab cutB sumB
  have z := expand D ca bc cutC sumC
  exact ⟨(Nat.add_le_add (lower cutA D) (lower bc D)).trans (by omega),
    (Nat.add_le_add (lower cutB D) (lower ca D)).trans (by omega),
    (Nat.add_le_add (lower cutC D) (lower ab D)).trans (by omega)⟩

def excess := cutCount D - target l m n
def pureExcess := pureCount D - pureTarget l m n

theorem target_eq : target l m n = H l m n + pureTarget l m n := by
  unfold target pureTarget
  rw [← H_eq_cut_minus_pair_add, show Z n l = Z l n from Nat.mul_comm _ _]
  omega

theorem surplus : count D + pureExcess D = H l m n + excess D := by
  have e := identity D
  have c := cut_lower D
  have p := pure_lower D
  have h := target_eq (l := l) (m := m) (n := n)
  unfold pureExcess excess
  omega

theorem lower_iff : H l m n ≤ count D ↔ pureExcess D ≤ excess D := by
  have := surplus D
  omega

end Cut

theorem minimum_witness (l m n : ℕ) : ∃ D : Drawing l m n, count D = cr l m n := by
  obtain ⟨D,h⟩ := witness l m n
  exact Nat.sInf_mem (s := Set.range (@count l m n)) ⟨_,D,h⟩

theorem three_cut (l m n : ℕ) :
    Z l (m+n) + Z m (l+n) + Z n (l+m) ≤ 2 * cr l m n := by
  obtain ⟨D,h⟩ := minimum_witness l m n
  rw [← h]
  exact Cut.twice_lower D

theorem three_cut_rect (l m n : ℕ) :
    Z l (m+n) + Z m (l+n) + Z n (l+m) ≤ 2 * Upper.rectilinear l m n :=
  (three_cut l m n).trans (Nat.mul_le_mul_left _ (cr_le_rectilinear l m n))

theorem cut_plus_pair (l m n : ℕ) :
    Z l (m+n) + Z m n ≤ cr l m n ∧
    Z m (n+l) + Z n l ≤ cr l m n ∧
    Z n (l+m) + Z l m ≤ cr l m n := by
  obtain ⟨D,h⟩ := minimum_witness l m n
  rw [← h]
  exact Cut.disjoint_lower D

/-- The remaining condition is quantified only over the actual drawings.
This theorem does not prove the surplus comparison. -/
theorem harborth_iff_surplus (l m n : ℕ) :
    cr l m n = H l m n ↔ ∀ D : Drawing l m n, Cut.pureExcess D ≤ Cut.excess D := by
  constructor
  · intro h D
    exact (Cut.lower_iff D).mp (h ▸ cr_le_count D)
  intro h
  obtain ⟨D,e⟩ := minimum_witness l m n
  exact le_antisymm (cr_le_H l m n) (((Cut.lower_iff D).mpr (h D)).trans_eq e)

#print axioms three_cut
#print axioms three_cut_rect
#print axioms cut_plus_pair
#print axioms harborth_iff_surplus
end
end Harborth.TripArc
