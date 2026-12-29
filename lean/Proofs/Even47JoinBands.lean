import Even47MatchVertical
import Even47MatchH
import Even47KeysBounds
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {c t j n : ℕ}

def joint (i j c t : ℕ) (J : Slot a d) :=
  zSlot a d * restoredRow i t J * Yslot a d * leftTail a d j (d-1+c) *
    bandSlot a d (d-1+c) J

theorem match_vertical_total (aa : 2 ≤ a) (g : Ready D ha i J) (hi : i ≤ a)
    (hc : 0 < c) (j : ℕ) :
    bandTotal D J j (d-1+c) =
      ∑ t ∈ Icc 1 (level a d), VV D (joint i j c t J) := by
  have z := free_band D aa g.shape (n:=d-1+c) (by omega) (all_rows_low g hi) j
  rw [mul_add,add_mul,add_mul,add_mul,map_add] at z
  apply Eq.trans (CharTwo.add_eq_zero.mp z)
  simp only [mul_sum,sum_mul,map_sum,joint]

theorem match_horizontal_joint (g : Ready D ha i J) (hi : i ≤ a) (hc : 0 < c)
    (cd : c ≤ d) (ht : 0 < t) (j : ℕ) :
    transferH D (rightTail a d i (a-1+t) * originalRow i t J)
      (columnFactor a d (2*j+1) (d-1+c) * bandSlot a d (d-1+c) J) =
      HH D (joint i (j+1) c t J) := by
  unfold originalRow
  rw [match_horizontal_total g hi hc cd ht j]
  unfold transferH joint restoredRow originalRow
  apply congrArg (HH D)
  ring

theorem joint_original (J : Slot a d) (i j c t : ℕ) :
    joint i j c t J =
    wz a d * Yslot a d * leftTail a d j (d-1+c) * matchTail a d i (a-1+t) *
      bandSlot a d (d-1+c) (wSlot a d ^ i * J) *
      rowBandSlot a d (a-1+t) (wSlot a d ^ i * J) := by
  unfold joint restoredRow originalRow
  rw [bandSlot_orig,show wz a d = wSlot a d * zSlot a d from rfl]
  ring

theorem band_late (g : Ready D ha i J) (hi : a < i) (hc : 0 < c) :
    bandSlot a d (d-1+c) J = 0 := by
  have h := band_cap g.shape (n:=d-1+c) (by omega)
  generalize bandSlot a d (d-1+c) J = V at h ⊢
  induction h using Submodule.span_induction with
  | mem _ he => obtain ⟨e,he,_⟩ := he;omega
  | zero => rfl
  | add _ _ _ _ x y => rw [x,y,zero_add]
  | smul _ _ _ x => rw [x,smul_zero]

#print axioms match_vertical_total
#print axioms match_horizontal_joint
#print axioms joint_original
end
end Harborth.Even47.Ordered
