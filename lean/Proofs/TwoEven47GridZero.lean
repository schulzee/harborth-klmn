import TwoEven47GridTests
import TwoEven47GridJoin
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Harborth.TwoEven47.Grid
def projections (D : B1 a d) (ha : 0 < a) (hd : 0 < d) (j : ℕ) : LevelZero D (limA D j) where
  X := (X a d j).domRestrict _
  Y := ((Y a d j).codRestrict (GSpace a d) Y_box).domRestrict _
  sep x hx hy := Subtype.ext (read_pair x.property hx (congrArg Subtype.val hy))
  box x := X_box x.val hd
  low x := low_box x.property hd
  high x := high_box x.property ha

theorem middle_bound (D : B1 a d) (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    finrank (K a d) (spaceA D j) ≤ finrank (K a d) (middleA D) + finrank (K a d) (middleB D) :=
  (sizeA D ha hd j).trans (projections D ha hd j).bound

theorem zero_bound (D : B1 a d) (ha : 0 < a) (hd : 0 < d) :
    2*(a*(a-1)*d*(d-1)) + sigma D 0 ≤ 2 * finrank (K a d) (center D) := by
  have g := center_dim ha hd (projections D ha hd 0)
  rw [sigma,← level_zero D (by omega)]
  omega

#print axioms middle_bound
#print axioms zero_bound
end
end Harborth.TwoEven47.Special
