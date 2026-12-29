import Even47FreeRow
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {t j n : ℕ}

def originalRow (i t : ℕ) (J : Slot a d) :=
  rowBandSlot a d (a-1+t) (wSlot a d ^ i * J)

def restoredRow (i t : ℕ) (J : Slot a d) :=
  wSlot a d ^ (i+1) * matchTail a d i (a-1+t) * originalRow i t J

theorem row_match_low (g : Ready D ha i J) (hi : i ≤ a) (ht : 0 < t) :
    restoredRow i t J + wSlot a d * (rightTail a d i (a-1+t) * originalRow i t J)
      ∈ degS a d a := by
  have v : originalRow i t J ∈ degS a d 0 := by
    refine Submodule.span_le.mpr ?_ (rowBandSlot_caps g.original ht)
    rintro _ ⟨e,he,rfl⟩
    exact mon_mem _ he.2.1.le
  have lo : wSlot a d * (wSlot a d ^ i * matchTail a d i (a-1+t) +
      rightTail a d i (a-1+t)) ∈ degS a d a := by
    refine Submodule.span_le.mpr ?_ (low_raise (row_difference a d i (a-1+t) hi))
    rintro _ ⟨e,he,rfl⟩
    exact mon_mem _ (Nat.le_of_lt_succ he.2.2.1)
  have z := degS_mul lo v
  rw [mul_add,add_mul,← mul_assoc,← pow_succ',mul_assoc (wSlot a d) (rightTail _ _ _ _)] at z
  exact z

theorem all_rows_low (g : Ready D ha i J) (hi : i ≤ a) :
    J + ∑ t ∈ Icc 1 (level a d), restoredRow i t J ∈ degS a d a := by
  have e := small_row_tail g.shape.box
  rw [rowStrip_split ha g,mul_sum] at e
  have h := Submodule.sum_mem (degS a d a) (t:=Icc 1 (level a d))
    (fun t ht => row_match_low (t:=t) g hi (mem_Icc.mp ht).1)
  rw [sum_add_distrib] at h
  have z := Submodule.sub_mem _ e h
  unfold originalRow at z
  rw [add_sub_add_right_eq_sub] at z
  have minus (x y : Slot a d) : x-y=x+y := by
    funext k p b r;exact CharTwo.sub_eq_add _ _
  rw [minus] at z
  exact z

#print axioms all_rows_low
end
end Harborth.Even47.Ordered
