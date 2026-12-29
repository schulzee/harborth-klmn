import Even47Products
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Limits
noncomputable section
variable {a d b c : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d} {e : Powers}

def keyRange (a d b : ℕ) (e : Powers) :=
  e.u+b < d ∧ e.s+b < a ∧ e.v < d+b ∧ e.y < a+b

theorem key_low (D : B1 a d) (h : J ∈ spanOf (low a d)) (he : keyRange a d b e) :
    H D (wz a d * J * mono e) = 0 := by
  refine bilinear _ ?_ h (mon_mem e he)
  intro f hf g hg
  unfold keyRange at hg
  unfold low at hf
  have t (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
      H D (mono (shiftP f g i j)) = 0 := by
    apply via_cyclic; simp only [short,shiftP]; omega
  rw [four_terms]
  simp only [map_add,t 0 0 (by decide) (by decide), t 0 1 (by decide) (by decide),
    t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide),add_zero]

theorem key_col (f : col D c) (he : keyRange a d b e) :
    H D (wz a d * highC ha f * mono e) = 0 := by
  unfold keyRange at he
  let m := d-1+c+e.u
  have hu : viaSum D (fun i p q r => gridValue f.val (s p) r q *
      u i ^ (m+1) * s p ^ e.s * u q ^ e.v * s r ^ e.y) = 0 := by
    by_cases h : c < b
    · exact col_short f (by unfold m; omega) (by omega) _ _
    · exact col_mono ha f _ (by omega) (by omega) (by omega)
  have hv : viaSum D (fun i p q r => gridValue f.val (s p) r q *
      u i ^ m * s p ^ e.s * u q ^ (e.v+1) * s r ^ e.y) = 0 := by
    by_cases h : c ≤ b
    · exact col_short f (by unfold m; omega) (by omega) _ _
    · exact col_mono ha f _ (by omega) (by omega) (by omega)
  have h := congrArg₂ (· + ·) hu hv
  rw [← via_add,zero_add] at h
  refine Eq.trans (congrArg (viaSum D) ?_) h
  funext i p q r
  simp only [Pi.mul_apply,wz,highC,mono,col_grid ha,m,pow_add,pow_one]
  ring

theorem key_row (f : row D c) (he : keyRange a d b e) :
    H D (wz a d * highR ha f * mono e) = 0 := by
  unfold keyRange at he
  let n := a-1+c+e.s
  have hs : viaSum D (fun i p q r => gridValue f.val (u i) r q *
      u i ^ e.u * s p ^ (n+1) * u q ^ e.v * s r ^ e.y) = 0 := by
    by_cases h : c < b
    · exact row_short f (by unfold n; omega) (by omega) _ _
    · exact row_mono ha f _ (by omega) (by omega) (by omega)
  have hy : viaSum D (fun i p q r => gridValue f.val (u i) r q *
      u i ^ e.u * s p ^ n * u q ^ e.v * s r ^ (e.y+1)) = 0 := by
    by_cases h : c ≤ b
    · exact row_short f (by unfold n; omega) (by omega) _ _
    · exact row_mono ha f _ (by omega) (by omega) (by omega)
  have h := congrArg₂ (· + ·) hs hy
  rw [← via_add,zero_add] at h
  refine Eq.trans (congrArg (viaSum D) ?_) h
  funext i p q r
  simp only [Pi.mul_apply,wz,highR,mono,row_grid ha,n,pow_add,pow_one]
  ring

theorem key_atom (h : Atom D ha J) (he : keyRange a d b e) :
    H D (wz a d * J * mono e) = 0 := by
  cases h with
  | box z => apply key_low D _ he; apply base_in; simp only [low]; omega
  | colL _ f => exact key_col f he
  | rowL _ f => exact key_row f he
  | colR _ f =>
    apply key_low D _ he; apply rev_span; apply highC_in; intros; simp only [low,Powers.flip]; omega
  | rowR _ f =>
    apply key_low D _ he; apply rev_span; apply highR_in; intros; simp only [low,Powers.flip]; omega

theorem key (h : J ∈ W D ha) (he : keyRange a d b e) :
    H D (wz a d * J * mono e) = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx => exact key_atom hx he
  | zero => simp
  | add x y _ _ h g => rw [mul_add,add_mul,map_add,h,g,add_zero]
  | smul c x _ h => rw [mul_smul_comm,smul_mul_assoc,map_smul,h,smul_zero]

theorem keys (h : J ∈ W D ha) (hb : b ≤ min a d - 1)
    (hu : e.u ≤ d-1-b) (hs : e.s ≤ a-1-b) (hv : e.v ≤ d-1+b) (hy : e.y ≤ a-1+b)
    (hd : 0 < d) : H D (wz a d * J * mono e) = 0 := by
  exact key h (b:=b) (by unfold keyRange; omega)

#print axioms key
#print axioms keys
end
end Harborth.Even47.Ordered
