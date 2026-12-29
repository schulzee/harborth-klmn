import TwoEven47InjectAPI

/-! R95 Lemma 10.3. The two equalities before differentiation. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {J N : Poly a b}
set_option maxHeartbeats 700000

private theorem symmetric_half (decomp : J = N + rev N) : rev J = J := by
  rw [decomp]
  change rename flip _ = _
  rw [map_add]
  exact (congrArg (rev N + ·) (rev_rev N)).trans (add_comm ..)

theorem half_col (van : Vanish G J) (decomp : J = N + rev N)
    (sym : col G (X 0 * X 3 * J * N) = col G (rev (X 0 * X 3 * J * N))) :
    col G (mono 0 1 1 0 * J^2) = R G (xi * X 1 * J * N) := by
  have sj := symmetric_half decomp
  have r : rev (X 0 * X 3 * J * N) = X 2 * X 1 * J * rev N := by
    unfold rev at sj ⊢
    simp only [map_mul,rename_X,sj]
    rfl
  rw [r] at sym
  have e := col_eta G (X 0 * J * N)
  rw [eta,add_mul,map_add,← CharTwo.sub_eq_add,sub_eq_zero] at e
  have h : col G (X 0 * X 1 * J * N) = col G (X 2 * X 1 * J * rev N) := by
    rw [← sym,show X 0 * X 1 * J * N = X 1 * (X 0 * J * N) by ring,e]
    congr 1; ring
  rw [show xi * X 1 * J * N = xi * (X 1 * N) * J by ring,R_col G van]
  have eq : mono 0 1 1 0 * J^2 = X 2 * X 1 * J * N + X 2 * X 1 * J * rev N := by
    rw [decomp]; simp only [mono]; ring
  rw [eq,map_add,← h,← map_add,xi]
  congr 1; ring

theorem half_mask (decomp : J = N + rev N)
    (orth : M G (wz * J * N) = 0)
    (mask : R G (xi * X 1 * J * N) =
      M G (xi * X 1 * J * N) + M G (rev (xi * X 1 * J * N))) :
    R G (xi * X 1 * J * N) = M G (xi * X 3 * J^2) := by
  have sj := symmetric_half decomp
  have r : rev (xi * X 1 * J * N) = xi * X 3 * J * rev N := by
    unfold rev at sj ⊢
    simp only [xi,map_mul,map_add,rename_X,sj]
    change (X 2 + X 0) * X 3 * J * rename flip N = _
    rw [add_comm]
  rw [mask,r,← map_add]
  have eq : xi * X 1 * J * N + xi * X 3 * J * rev N =
      wz * J * N + xi * X 3 * J^2 := by
    have t : rev N = J - N := by rw [decomp,add_comm,add_sub_cancel_right]
    rw [t,CharTwo.sub_eq_add]
    simp only [xi,wz]
    ring
  rw [eq,map_add,orth,zero_add]

#print axioms half_col
#print axioms half_mask

end
end Harborth.TwoEven47.Inject
