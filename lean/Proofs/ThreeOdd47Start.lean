import ThreeOdd47CentralDiag
import ThreeOdd47Chain

/-! R96 §§11–12. Starting and restarting the division, with both identities.
The remaining inputs are the lift construction and the transfer of tests. -/
namespace Harborth.ThreeOdd47.Slot
open Harborth.TripArc Harborth.MainConjecture

theorem start : StartGoal := by
  intro a b _ _ G
  refine ⟨?_,fun _ hf hz => prepare_next hf hz⟩
  intro W hw f hf hz
  have hd := hw.zero f hf hz
  obtain ⟨S,hs,rfl⟩ := hw.present f hf
  refine ⟨⟨S,direct_prepared hs hz hd,direct_sum S⟩,?_⟩
  intro hr
  obtain ⟨p,hp,eq⟩ := symmetric_half hs hr hd
  have hb := bound_direct hs
  rw [eq] at hz hb
  exact ⟨_,sym_prepared (Or.inl (correct_lift hs hp)) rfl hz hb,eq⟩

theorem price_of_lifts (raw : RawGoal) (tr : TransferGoal) : SPo :=
  price_of_systems (space_of_raw raw) start tr

theorem odd_of_lifts (raw : RawGoal) (tr : TransferGoal)
    {l m n : ℕ} (hl : Odd l) (hm : Odd m) (hn : Odd n) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n :=
  all_of_price (price_of_lifts raw tr) hl hm hn

#print axioms start
#print axioms price_of_lifts
#print axioms odd_of_lifts
end Harborth.ThreeOdd47.Slot
