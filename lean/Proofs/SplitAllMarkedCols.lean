import SplitAllMarked
namespace Harborth.SplitAll.Marked
open Harborth.Paper1 Harborth.Paper2 Harborth.Paper2.Balanced
open Finset Polynomial
noncomputable section
variable {K : Type} [Field K] [CharP K 2]
set_option maxHeartbeats 1800000

lemma columns (s : R → K) (u : J → K) (hs : Function.Injective s) (hu : Function.Injective u) :
    ∃ Q : K → K → K, Box 8 8 Q ∧ (∀ x y, Q x y = Q y x) ∧ Q (u 0) (u 8) ≠ 0 ∧
      ∀ i j, i ≠ j → (i.val < 8 ↔ j.val < 8) → Q (u i) (u j) = 0 := by
  let A := rootsPoly u firstCols
  let B := rootsPoly u lastCols
  let W := fun x y => A.eval x * B.eval y + B.eval x * A.eval y
  have box : Box (8+1) (8+1) W := wedge_box A B
    ((deg u firstCols).trans_lt (by decide)) ((deg u lastCols).trans_lt (by decide))
  obtain ⟨Q,bq,h⟩ := box.factor hs (by decide) (by intro i; simp [W,mul_comm,CharTwo.add_self_eq_zero])
  refine ⟨Q,bq,symmetric_quotient h (by intro x y; unfold W;ring),?_,?_⟩
  · intro z
    have e := h (u 0) (u 8)
    have a : A.eval (u 0) = 0 := (vanish u hu firstCols 0).mpr (by decide)
    have b : B.eval (u 0) ≠ 0 := mt (vanish u hu lastCols 0).mp (by decide)
    have c : A.eval (u 8) ≠ 0 := mt (vanish u hu firstCols 8).mp (by decide)
    exact mul_ne_zero b c (by simpa [W,a,z] using e)
  intro i j ne same
  have nz : u i + u j ≠ 0 := by rw [← CharTwo.sub_eq_add];exact sub_ne_zero.mpr (hu.ne ne)
  apply (mul_eq_zero.mp (show (u i+u j)*Q (u i) (u j) = 0 from ?_)).resolve_left nz
  rw [← h]
  by_cases l : i.val < 8
  · have a : A.eval (u i) = 0 := (vanish u hu firstCols i).mpr (by simp [firstCols,l])
    have b : A.eval (u j) = 0 := (vanish u hu firstCols j).mpr (by simp [firstCols,same.mp l])
    simp [W,a,b]
  have a : B.eval (u i) = 0 := (vanish u hu lastCols i).mpr (by simp [lastCols];omega)
  have b : B.eval (u j) = 0 := (vanish u hu lastCols j).mpr (by simp [lastCols];omega)
  simp [W,a,b]
#print axioms columns
end
end Harborth.SplitAll.Marked
