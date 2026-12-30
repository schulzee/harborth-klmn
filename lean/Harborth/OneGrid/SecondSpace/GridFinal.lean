import Harborth.OddGrid.Final
import Harborth.OneGrid.SecondSpace.LiftStep
import Harborth.OneGrid.SecondSpace.Lift
import Harborth.OddGrid.Admissible

/-!
# One grid: the second space: GridFinal
Paper: Section `sec:W2`, Proposition `prop:W2`.
Parts: GridBound, GridFinal. Main result: `singleGrid`, the second inequality on one odd grid
(Theorem `thm:second`).
-/

/-! ### GridBound -/
section
namespace Harborth.OddPairs
open Finset Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open Module

theorem family_bound (tr : TransferGoal) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (F : Families G) : cost G 0 ≤ excess G := by
  obtain ⟨f,li,mem⟩ := stages F (by omega) (by omega) (min a b) le_rfl
  let W := Submodule.span (K a b) (Set.range f)
  have inc : W ≤ allGen G := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (mem i).1)
  have rep (x : W) : ∃ S T, GenA G S ∧ GenB G T ∧ x.val = S.r 0 + rev (T.r 0) :=
    inc x.property
  choose S T h k r using rep
  have cap := admissible_bound tr ha hb G W (fun i => ⟨S i,T i⟩)
    (fun i => (gen_lift (h i) (k i)).1) r (fun i j => (gen_lift (h i) (k j)).2)
  unfold W at cap
  rw [finrank_span_eq_card li,Fintype.card_fin] at cap
  have e := Int.ofNat_le.mpr cap
  push_cast at e
  unfold cost excess
  rw [le_sub_iff_add_le,add_comm]
  simp_rw [add_comm (sigmaA G 0 _ : ℤ)]
  exact e

theorem grid_of_families (first : First.Goal)
    (build : ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ G : B1 a b 1, Nonempty (Families G)) :
    Harborth.OddPairs.SingleGrid := by
  intro a b ha hb G
  obtain ⟨F⟩ := build ha hb G
  exact family_bound (Transfer.of_first first) ha hb F

end
end Harborth.OddPairs
end

/-! ### GridFinal -/
section
namespace Harborth.OddPairs

theorem singleGrid : SingleGrid :=
  grid_of_families OddGrid.Slot.First.first families

end Harborth.OddPairs
end
