import TwoEven47SingleRowBase
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {z e : ℕ → Ordered.Slot a b}
set_option maxHeartbeats 1000000

theorem rowA (hj : 0 < j) (R : Positive.ReadyA G j z)
    (shape : ∀ i, i ≤ j → z i ∈ Ordered.spanOf (Positive.ShapeA a b j i)) :
    ∃ T Z, Row G (gapA a b) (capA a b) T Z ∧ tab Z = Positive.tail j 0 z := by
  refine single_row shape ?_ R.same ?_ ?_ ?_
  · simp only [Positive.ShapeA,dim,rim,capA];intros;omega
  · exact Grid.lift_span (P:=Positive.deltaA a b)
      (by simp only [Positive.deltaA,gapA];intros;omega) R.correction
  · simp only [gapA,dim,capA];intros;omega
  · intro i hi x y s t h
    apply R.tests i hi
    simp only [Positive.testA,tbox] at *
    omega

#print axioms rowA

theorem rowB (hj : 0 < j) (R : Positive.ReadyB G j z)
    (shape : ∀ i, i ≤ j → z i ∈ Ordered.spanOf (Positive.ShapeB a b j i)) :
    ∃ T Z, Row G (gapB a b) (capB a b) T Z ∧ tab Z = Positive.tail j 0 z := by
  refine single_row shape ?_ R.same ?_ ?_ ?_
  · simp only [Positive.ShapeB,dim,rim,capB];intros;omega
  · exact Grid.lift_span (P:=Positive.deltaB a b)
      (by simp only [Positive.deltaB,gapB];intros;omega) R.correction
  · simp only [gapB,dim,capB];intros;omega
  · intro i hi x y s t h
    apply R.tests i hi
    simp only [Positive.testB,tbox] at *
    omega

#print axioms rowB
end
end Harborth.TwoEven47.Inject
