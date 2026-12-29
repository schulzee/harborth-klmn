import ThreeOdd47TransferGrade
import ThreeOdd47TransferDivide

/-! R96 equation (9.3). -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

theorem mask_support (h : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i) :
    S.J * (xi * (L u w * W S (2*i))) ∈ four a b (4*a) (4*b) (2*a+2*b) (2*a+2*b) := by
  have k : L u w * W S (2*i) ∈ span a b (fun x y s t =>
      x+s+2 < 2*a ∧ y+t+2 ≤ 2*b ∧ x+t+2 < a+b ∧ y+s+2 < a+b) := by
    apply shift_mem (W_mem h _)
    unfold grade; intros; omega
  have r : xi * (L u w * W S (2*i)) ∈ four a b (2*a) (2*b) (a+b) (a+b) :=
    span_mul xi_mem k (by intros; omega)
  exact span_mul (J_mem h) r (by intros; omega)

theorem mask_free (h : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i) :
    M G (xi * rev (S.r 0) * (rev (L u w) * rev (W S (2*i)))) = 0 := by
  have r : rev (S.r 0) ∈ span a b (fun _ _ s t => s < a ∧ t < b) :=
    span_rev (r_mem h 0) (by unfold shape; intros; omega)
  have k : rev (L u w) * rev (W S (2*i)) ∈ span a b (fun _ _ s t =>
      s+2 ≤ a ∧ t+2 ≤ b) := by
    rw [show rev (L u w) * rev (W S (2*i)) = rev (L u w * W S (2*i)) by
      unfold rev; rw [map_mul]]
    have l : L u w * W S (2*i) ∈ span a b (fun x y _ _ => x+2 ≤ a ∧ y+2 ≤ b) := by
      apply shift_mem (W_mem h _)
      rintro x y s t ⟨_,_,_,_,_,j,p⟩; omega
    exact span_rev l (by intros; omega)
  have m : xi * rev (S.r 0) ∈ span a b (fun _ _ s t => s ≤ a ∧ t < b) :=
    span_mul xi_mem r (by intros; omega)
  exact free_target G (span_mul m k (by intros; omega))

theorem reflect_like (h : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i) :
    M G (xi * rev (S.r 0) * (L u w * W S (2*i))) =
      F G S (2*i) (L u w * rev (W S 0)) := by
  have k : M G (wz * L u w * S.A.r (2*i) * rev (S.A.r 0)) = 0 ∧
      M G (wz * L u w * S.B.r (2*i) * rev (S.B.r 0)) = 0 := by
    rcases h with h|h
    · exact ⟨likeA h h (by omega) (by omega),likeB h h (by omega) (by omega)⟩
    exact ⟨likeC h h (by omega) (by omega),by simp [zero_tail S.B h.dimB]⟩
  apply CharTwo.add_eq_zero.mp
  unfold F
  rw [← map_add]
  have r := congrArg₂ (· + ·) k.1 k.2
  rw [← map_add,add_zero] at r
  convert r using 2
  have x : rev (X 1 : Poly a b) = X 3 := by simp [rev,flip]
  have y : rev (X 3 : Poly a b) = X 1 := by simp [rev,flip]
  simp only [W,System.r,rev,map_add,map_mul,show rename flip (X 1 : Poly a b) = X 3 from x,
    show rename flip (X 3 : Poly a b) = X 1 from y,wz,xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem mask : MaskGoal := by
  intro a b ha hb G S p h i u w hi hu hw hw'
  have dξ : xi ∣ S.J * (xi * (L u w * W S (2*i))) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have e := mask_rule G (mask_support p.kind hu hw') dξ
  rw [R_col G (ordered_mul G p.vanish _) dξ,col_zero G (dvd_mul_of_dvd_left h.1 _)] at e
  have r : rev (S.J * (xi * (L u w * W S (2*i)))) =
      S.J * (xi * (rev (L u w) * rev (W S (2*i)))) := by
    have j : rev S.J = S.J := rev_twice _
    have x : rev (xi : Poly a b) = xi := by simp [rev,flip,xi,add_comm]
    unfold rev at *
    rw [map_mul,j,map_mul,x,map_mul]
  rw [r,System.J,add_mul,add_mul (S.r 0),map_add,map_add (M G) (_ * (_ * (_ * _))) (_ * _)] at e
  simp only [← mul_assoc,mul_comm _ (xi : Poly a b)] at e
  simp only [mul_assoc] at e
  have r₁ := reflect_like p.kind hu hw'
  have r₂ := mask_free p.kind hu hw'
  simp only [mul_assoc] at r₁ r₂
  rw [r₁,r₂,add_zero] at e
  apply CharTwo.add_eq_zero.mp
  unfold F at *
  simpa only [add_assoc,mul_assoc] using e.symm

#print axioms mask
end
end Harborth.ThreeOdd47.Slot.Transfer
