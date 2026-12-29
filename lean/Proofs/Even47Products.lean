import Even47Atoms
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Limits
noncomputable section
variable {a d c t : ℕ} {D : B1 a d} {ha : 0 < a} {J L : Slot a d}

theorem cr_pair (aa : 2 ≤ a) (dd : 2 ≤ d) (f : col D c) (g : row D t) :
    H D (wz a d * highC ha f * highR ha g) = 0 := by
  refine Eq.trans (congrArg (viaSum D) ?_) (col_row aa dd f g
    (fun i p => u i ^ (d-1+c) * s p ^ (a-1+t)))
  funext i p q r
  simp only [Pi.mul_apply,wz,highC,highR,col_grid ha,row_grid ha]
  ring

theorem col_atom (aa : 2 ≤ a) (dd : 2 ≤ d) (f : col D c) (h : Atom D ha J) :
    H D (wz a d * highC ha f * J) = 0 := by
  cases h with
  | box z =>
    refine Eq.trans (congrArg (viaSum D) ?_) (col_box ha f z)
    funext i p q r
    simp only [Pi.mul_apply,wz,highC,col_grid ha]; ring
  | colL _ g => exact col_col ha f g
  | rowL _ g => exact cr_pair aa dd f g
  | colR _ g => exact col_rev_col ha f g
  | rowR _ g => exact col_rev_row ha f g

theorem row_atom (aa : 2 ≤ a) (dd : 2 ≤ d) (f : row D c) (h : Atom D ha J) :
    H D (wz a d * highR ha f * J) = 0 := by
  cases h with
  | box z =>
    refine Eq.trans (congrArg (viaSum D) ?_) (row_box ha f z)
    funext i p q r
    simp only [Pi.mul_apply,wz,highR,row_grid ha]; ring
  | colL _ g => rw [mul_right_comm]; exact cr_pair aa dd g f
  | rowL _ g => exact row_row ha f g
  | colR _ g => exact row_rev_col ha f g
  | rowR _ g => exact row_rev_row ha f g

theorem low_or_orth (aa : 2 ≤ a) (dd : 2 ≤ d) (h : Atom D ha J) :
    J ∈ spanOf (low a d) ∨ ∀ L, Atom D ha L → H D (wz a d * J * L) = 0 := by
  cases h with
  | box z => left; apply base_in; simp only [low]; omega
  | colL _ f => exact Or.inr (fun _ => col_atom aa dd f)
  | rowL _ f => exact Or.inr (fun _ => row_atom aa dd f)
  | colR _ f => left; apply rev_span; apply highC_in; intros; simp only [low,Powers.flip]; omega
  | rowR _ f => left; apply rev_span; apply highR_in; intros; simp only [low,Powers.flip]; omega

theorem products (aa : 2 ≤ a) (dd : 2 ≤ d) (h : J ∈ W D ha) (g : L ∈ W D ha) :
    H D (wz a d * J * L) = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    induction g using Submodule.span_induction with
    | mem y hy =>
      rcases low_or_orth aa dd (show Atom D ha x from hx) with u|u
      · rcases low_or_orth aa dd (show Atom D ha y from hy) with v|v
        · exact low_pair D u v
        · rw [mul_right_comm]; exact v x hx
      · exact u y hy
    | zero => simp
    | add x y _ _ h g => rw [mul_add,map_add,h,g,add_zero]
    | smul c x _ h => rw [mul_smul_comm,map_smul,h,smul_zero]
  | zero => simp
  | add x y _ _ h g => rw [mul_add,add_mul,map_add,h,g,add_zero]
  | smul c x _ h => rw [mul_smul_comm,smul_mul_assoc,map_smul,h,smul_zero]

theorem isotropic (aa : 2 ≤ a) (dd : 2 ≤ d) (h : J ∈ W D ha) (g : L ∈ W D ha) :
    R D (wz a d * J * L) = 0 := by
  have e : rev (wz a d * J * L) = wz a d * rev J * rev L := by
    funext i p q r
    simp only [rev,wz,Pi.mul_apply]; ring
  rw [split_pair D (safe_W h) (safe_W g),e,products aa dd h g,
    products aa dd (reverse_W h) (reverse_W g),add_zero]

#print axioms products
#print axioms isotropic
end
end Harborth.Even47.Ordered
