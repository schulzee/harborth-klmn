import TripPeelMantelCost
import TripPeelRestrict

namespace Harborth.TripArc.Peel
open Harborth.MainConjecture Cut Finset
open scoped Classical
noncomputable section
variable {a b c : ℕ}

/-- Q is the sum of the core, core-star and star-star costs less the
Harborth baseline. The same deletion works for all positive weights. -/
theorem weighted (D : Drawing (2*a) (2*b) (2*(c+1)))
    (u v : Fin (2*(c+1))) (hne : u ≠ v) (h : cross D (star u) (star v) = 0) :
    ∃ e : Fin (2*c) ↪ Fin (2*(c+1)), (∀ i, u ≠ e i ∧ v ≠ e i) ∧
    ∀ t : ℝ, 0 < t → Q a b c (sub D e) t ≤ Q a b (c+1) D t := by
  obtain ⟨e,avoid,part⟩ := separate (n:=2*c) u v hne
  refine ⟨e,avoid,fun t ht => ?_⟩
  have cc := core_cost t D u v hne h ht
  have each (i : Fin (2*c)) := pair_lower D t ht u v (e i) hne (avoid i).1 (avoid i).2 h
  have s := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  push_cast at s
  have z := lost D e t u v ht part
  unfold Q Bridge26.baseline
  push_cast
  linarith only [s,cc,z]

#print axioms weighted
end
end Harborth.TripArc.Peel
