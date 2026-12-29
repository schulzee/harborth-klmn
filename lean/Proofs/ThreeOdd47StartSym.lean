import ThreeOdd47StartDirect
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

theorem rev_J (S : System a b) : rev S.J = S.J := by rw [System.J,rev_add,rev_rev,add_comm]

theorem central_iso (hs : Central G S) : M G (wz*S.direct*rev S.direct) = 0 := by
  have h := likeC hs hs (l:=0) (g:=0) (h:=0) le_rfl le_rfl
  simp only [System.direct,nilB hs,show rev (0 : Poly a b) = 0 by simp [rev],add_zero]
  simpa [mono] using h

theorem sym_mask (hm : M G (wz*S.direct*rev S.direct) = 0) :
    M G (xi * X 1 * (S.J * S.direct) + xi * X 3 * rev (S.J * S.direct)) =
      M G (xi * X 1 * S.direct^2 + xi * X 3 * rev (S.direct^2)) := by
  rw [rev_mul,rev_J,← direct_sum,show ∀ t : Poly a b, rev (t^2) = (rev t)^2 from
      fun _ => map_pow (rename flip) _ _]
  conv_rhs => rw [← add_zero (M G _),← hm,← map_add]
  congr 1
  unfold wz xi; ring

theorem start_sym (hs : Lift G S ∨ Central G S) (hz : ordered G S.J = 0)
    (hd : S.J ∈ directed a b) (hm : M G (wz*S.direct*rev S.direct) = 0) :
    StartX G S := by
  apply First.start_of_square hs
  rw [← direct_sq hs,← sym_mask hm]
  apply square_col
  · apply span_mul hd (properties hs).1
    intros; omega
  · exact ordered_mul G hz _
  · have d := diag_J S
    unfold diag at *
    rw [map_mul,d,zero_mul]
  · rw [rev_mul,rev_J,← mul_add,direct_sum,pow_two]

#print axioms start_sym
end
end Harborth.ThreeOdd47.Slot
