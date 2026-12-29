import ThreeOdd47Binary
import K24LegDeficit


/-! Produce the binary (B1) input directly from the continuous drawing model.
The existing polygonal stars approximation controls each independent pair. -/
namespace Harborth.ThreeOdd47
open Harborth.Upper Harborth.TripArc Harborth.BasePaper.Pencil
open Harborth.Even47 (F)
open scoped Classical
noncomputable section
variable {l m n a h : ℕ} (D : Stars l m n)

variable (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
def fullCount (B : Strip.B1 F l m n) : ℕ :=
  (∑ e, ∑ f, if Separate e f ∧ B.bit e f = 1 then 1 else 0)/2

theorem free {e f : Edge l m n} (sep : Separate e f) :
    (binary D hl hm hn).bit e f = (D.wt e f : F) := by
  change fixed D hl hn e f = _
  rw [fixed,correction_free _ sep,sub_zero,D.matrix_free sep]

include hl hm hn in
theorem realizePair (G : Drawing l m n) :
    ∃ B : Strip.B1 F l m n, ∀ e f, Separate e f → B.bit e f = 1 → 1 ≤ Cut.score G e f := by
  obtain ⟨P,hp⟩ := Peel.stars_pointwise G
  refine ⟨binary P hl hm hn,fun e f sep hit => ?_⟩
  rw [free P hl hm hn sep] at hit
  have pos : P.wt e f ≠ 0 := fun hz => by rw [hz,Nat.cast_zero] at hit; exact zero_ne_one hit
  exact (Nat.one_le_iff_ne_zero.mpr pos).trans (hp e f)

include hl hm hn in
theorem realizeTotal (G : Drawing l m n) :
    ∃ B : Strip.B1 F l m n, fullCount B ≤ count G := by
  obtain ⟨B,hb⟩ := realizePair hl hm hn G
  refine ⟨B,?_⟩
  unfold fullCount
  change _ ≤ (∑ e, ∑ f, Cut.score G e f)/2
  refine Nat.div_le_div_right (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_)
  split
  · next H => exact hb e f H.1 H.2
  · exact Nat.zero_le _

#print axioms realizePair
#print axioms realizeTotal
end
end Harborth.ThreeOdd47
