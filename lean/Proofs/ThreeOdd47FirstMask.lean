import ThreeOdd47FirstBounds
import ThreeOdd47TransferMask

/-! R96 Step 4. The mask identity on the shifted terms. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b n : ℕ} {G : B1 a b 1} {S : System a b}

def test (G : B1 a b 1) (S : System a b) (j : ℕ) (f : Poly a b) :=
  M G (xi * totalX S j * f)

theorem shift_test {T : Tail a b} {f : Poly a b} (hn : 0 < n)
    (z : ∀ l ≥ n, M G (wz * mono (l-n) l 0 0 * T.r l * f) = 0) :
    M G (wz * shift T n * f) = 0 := by
  simp only [shift,if_neg hn.ne',mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l h => ?_
  rw [← mul_assoc,z l (mem_Ico.mp h).1,nsmul_zero]

theorem reflect (H : Lift G S ∨ Central G S) (hn : 0 < n) :
    M G (xi * rev (S.r 0) * totalY S n) = test G S n (rev (totalY S 0)) := by
  have k : M G (wz * shift S.A n * rev (S.A.r 0)) = 0 ∧
      M G (wz * shift S.B n * rev (S.B.r 0)) = 0 := by
    constructor
    · apply shift_test hn
      intro l hl
      rcases H with h|h
      · exact likeA h h (by omega) le_rfl
      exact likeC h h (by omega) le_rfl
    · apply shift_test hn
      intro l hl
      rcases H with h|h
      · exact likeB h h (by omega) le_rfl
      simp [zero_tail S.B h.dimB]
  apply CharTwo.add_eq_zero.mp
  unfold test
  rw [← map_add]
  have r := congrArg₂ (· + ·) k.1 k.2
  rw [← map_add,add_zero] at r
  apply Eq.trans _ r
  congr 1
  simp only [totalY,totalX,System.r,shift_zero,rev,map_add,map_mul,rename_X,
    show flip 1=3 from rfl,show flip 3=1 from rfl,wz,xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem mask (P : Prepared G S) (hn : 0 < n) :
    fold (col G) (S.J * (xi * totalY S n)) =
    test G S 0 (totalY S n) + test G S n (rev (totalY S 0)) + test G S 0 (rev (totalY S n)) := by
  have k := Y_mem P.kind hn
  have z : M G (xi * rev (S.r 0) * rev (totalY S n)) = 0 := by
    have r : rev (S.r 0) ∈ span a b (fun _ _ s t => s < a ∧ t < b) :=
      span_rev (r_mem P.kind 0) (by unfold shape; intros; omega)
    have t : rev (totalY S n) ∈ span a b (fun _ _ s t => s+n ≤ a ∧ t ≤ b) :=
      span_rev k (by intros; omega)
    have m : xi * rev (S.r 0) ∈ span a b (fun _ _ s t => s ≤ a ∧ t < b) :=
      span_mul xi_mem r (by intros; omega)
    exact free_target G (span_mul m t (by intros; omega))
  have m : xi * totalY S n ∈ span a b (fun x y s t =>
      x+s < 2*a ∧ y+t ≤ 2*b ∧ x+t < a+b ∧ y+s ≤ a+b) :=
    span_mul xi_mem k (by intros; omega)
  have dξ : xi ∣ S.J * (xi * totalY S n) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have e := mask_rule G (span_mul (J_mem P.kind) m (by intros; omega)) dξ
  rw [R_col G (ordered_mul G P.vanish _) dξ] at e
  have r : rev (S.J * (xi * totalY S n)) = S.J * (xi * rev (totalY S n)) := by
    have j : rev S.J = S.J := rev_twice _
    have x : rev (xi : Poly a b) = xi := by simp [rev,flip,xi,add_comm]
    unfold rev at *
    rw [map_mul,j,map_mul,x]
  have eq (u : Poly a b) : M G (S.J * (xi * u)) =
      test G S 0 u + M G (xi * rev (S.r 0) * u) := by
    rw [System.J,add_mul,map_add,test,totalX,shift_zero,shift_zero,← System.r]
    congr 2 <;> ring
  rw [e,r,eq,eq,reflect P.kind hn,z,add_zero]

#print axioms mask
end
end Harborth.ThreeOdd47.Slot.First
