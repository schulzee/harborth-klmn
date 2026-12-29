import ThreeOdd47FirstMask

/-! R96 (8.13). The surviving mixed product uses the A-test against B at zero. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b n j : ℕ} {G : B1 a b 1} {S : System a b}

def bil (S : System a b) (j k : ℕ) :=
  eta * shift S.A j * shift S.A k + X 3 * totalX S j * totalX S k

def corr (S : System a b) (j k : ℕ) :=
  theta * X 1 * (eta * next S.A j * next S.A k +
    X 3 * (next S.A j + next S.B j) * (next S.A k + next S.B k))

theorem direct_term (H : Lift G S ∨ Central G S) (r i : ℕ) :
    test G S (r+1) (totalD S i) =
      M G (xi * (bil S (r+1) i + corr S r i)) := by
  have z : M G (wz * shift S.B (r+1) * coeffs S.A i) = 0 := by
    apply shift_test (by omega)
    intro l hl
    rcases H with h|h
    · rw [show wz * mono (l-(r+1)) l 0 0 * S.B.r l * coeffs S.A i =
          wz * S.B.r l * (mono (l-(r+1)) l 0 0 * coeffs S.A i) by ac_rfl]
      apply h.vanB
      apply shift_mem (coeffA_mem (.inl h) i)
      unfold testB faceA; intros; omega
    · simp [zero_tail S.B h.dimB]
  rw [test,← add_zero (M G _),← z,← map_add]
  congr 1
  unfold bil corr totalD totalX
  rw [step (stopA H) i,step (stopB H) i,shift_next (stopA H) r,shift_next (stopB H) r]
  unfold xi eta wz
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero,
    show (4 : Poly a b) = 0 by rw [show (4 : Poly a b) = 2+2 by ring,CharTwo.add_self_eq_zero]]

theorem direct_end (H : Lift G S ∨ Central G S) (hn : 0 < n) :
    M G (xi * bil S 0 n) = test G S 0 (totalY S n) := by
  have z : M G (wz * shift S.A n * S.B.r 0) = 0 := by
    apply shift_test hn
    intro l hl
    rcases H with h|h
    · exact h.mixA _ _ _ (by omega) le_rfl
    · simp [zero_tail S.B h.dimB]
  rw [test,← add_zero (M G _),← z,← map_add]
  congr 1
  simp only [bil,totalX,totalY,eta,xi,wz,shift_zero]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem direct (H : Lift G S ∨ Central G S) (hj : 0 < j) :
    ∑ r ∈ range (2*j), test G S (r+1) (totalD S (2*j-(r+1))) =
      M G (xi * (mono 0 1 0 0 * (shift S.A j)^2 + mono 0 0 0 1 * (shift S.B j)^2)) +
      test G S 0 (totalY S (2*j)) := by
  have h := center (fun k => bil S k (2*j-k)) j (by
    intro p q e; rw [show 2*j-p=q by omega,show 2*j-q=p by omega]; unfold bil; ring)
  rw [sum_range_succ',Nat.sub_zero,show 2*j-j=j by omega] at h
  have c := mirror (fun r => corr S r (2*j-(r+1))) j (by
    intro p q e
    rw [show 2*j-(p+1)=q by omega,show 2*j-(q+1)=p by omega]
    unfold corr; ring)
  have d : bil S j j = mono 0 1 0 0 * (shift S.A j)^2 + mono 0 0 0 1 * (shift S.B j)^2 := by
    simp [bil,totalX,eta,mono,CharTwo.add_sq]
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  simp only [direct_term H]
  rw [← map_sum,← mul_sum,sum_add_distrib,c,add_zero,← d,← h,mul_add,map_add,
    direct_end H (by omega),add_assoc,CharTwo.add_self_eq_zero,add_zero]

#print axioms direct
end
end Harborth.ThreeOdd47.Slot.First
