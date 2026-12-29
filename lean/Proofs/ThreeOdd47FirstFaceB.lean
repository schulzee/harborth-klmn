import ThreeOdd47FirstFaceA
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

set_option maxHeartbeats 900000 in
theorem test_v (H : Lift G S ∨ Central G S) (r : ℕ) (m : g ∈ central a b) :
    M G (next S.B r * (wz * (v*g))) = M G (coeffs S.B r * (wz*g)) := by
  have u : Basic G (X 0 * shift S.B (r+1)) := by
    intro x y s t hx hy hs ht
    rw [show wz * (X 0 * shift S.B (r+1)) * mono x y s t =
      wz * shift S.B (r+1) * mono (x+1) y s t by simp [mono,pow_succ]; ring]
    apply shift_test (by omega)
    intro l hl
    rcases H with h|h
    · rw [show wz * mono (l-(r+1)) l 0 0 * S.B.r l * mono (x+1) y s t =
          wz * S.B.r l * (mono (l-(r+1)) l 0 0 * mono (x+1) y s t) by ac_rfl,mono_mul]
      apply h.vanB
      apply mono_mem
      unfold testB; omega
    · simp [zero_tail S.B h.dimB]
  have z (F : Poly a b) (p : Basic G F) : M G (F * (wz*g)) = 0 := by
    rw [mul_left_comm,← mul_assoc]
    exact span_test m (fun x y s t e => p x y s t e.1 e.2.1 e.2.2.1 e.2.2.2)
  have w := congrArg₂ (· + ·) (z _ (basic_shift_B H r)) (z _ u)
  rw [← map_add,step (stopB H) r,shift_next (stopB H),add_zero] at w
  apply CharTwo.add_eq_zero.mp
  rw [← map_add]
  apply Eq.trans _ w
  congr 1
  unfold theta
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem diff_B_inner (H : Lift G S ∨ Central G S) (r : ℕ)
    (d : f ∈ span a b (rectB (a-1) b (a-1) b)) (ha : 2 ≤ a) :
    diff G S.B r f = 0 := by
  have z : M G (coeffs S.B r * sym f) = 0 :=
    free_target G (span_mul (coeffB_mem H r) (sym_mem d) (by unfold faceB rectB; intros; omega))
  have q : M G (next S.B r * residue f f) = 0 := by
    rcases H with h|h
    · exact test_next h.vanB (residue_mem d d le_rfl (by omega)) (residue_dvd rfl)
        (by unfold testB; intros; omega)
    · simp [next,zero_tail S.B h.dimB]
  rw [diff,eval_step (stopB H),q,z,add_zero]

set_option maxHeartbeats 1200000 in
theorem diff_B_top (H : Lift G S ∨ Central G S) (r : ℕ)
    {x y s t : ℕ} (p : faceB a b j x y s t) (hs : s=a) :
    diff G S.B r (X 3 * mono x y s t) = M G (X 1 * coeffs S.B r * mono x y s t) := by
  unfold faceB at p
  let B : Poly a b := mono x y s t
  let D : Poly a b := X 3 * B
  let Z : Poly a b := mono x y (s-1) t
  have zd : Z ∈ central a b := mono_mem (by omega)
  have bz : X 2 * Z = B := by
    unfold Z B mono
    rw [show (X 2 : Poly a b)^s = X 2^(s-1) * X 2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  have h : D ∈ span a b (rectB (a-1) b a b) := by
    rw [show D = mono x y s (t+1) by unfold D B; simp [mono,pow_succ]; ring]
    exact mono_mem (by unfold rectB; omega)
  have rD : rho D ∈ span a b (rectB a b (a-1) b) := by
    apply span_map rho.toLinearMap h
    intro x y s t m
    rw [AlgHom.toLinearMap_apply,rho_mono]
    exact mono_mem (by unfold rectB at *; omega)
  have vD : rev D ∈ span a b (rectB a b (a-1) b) := span_rev h (by unfold rectB; intros; omega)
  have k : residue D D + wz * (v*Z) =
      X 0 * eta * D + theta * rho D + X 1 * xi * rev D := by
    unfold residue sym theta eta xi wz v
    generalize rho D = U
    generalize rev D = W
    unfold D
    rw [← bz]
    ring_nf
    simp [show (3 : Poly a b) = 1 by rw [show (3 : Poly a b) = 2+1 by ring,show (2 : Poly a b) = 0 from CharTwo.two_eq_zero,zero_add],show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  have m : residue D D + wz * (v*Z) ∈ span a b (rectB (a+1) (b+1) a (b+1)) := by
    have xη : (X 0 * eta : Poly a b) ∈ span a b (rectB 1 1 0 1) := by
      rw [show (X 0 * eta : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 by simp [mono,eta,mul_add]]
      exact Submodule.add_mem _ (mono_mem (by unfold rectB; decide)) (mono_mem (by unfold rectB; decide))
    have th : (theta : Poly a b) ∈ span a b (rectB 1 1 1 1) := by
      rw [show (theta : Poly a b) = mono 1 1 0 0 + mono 0 0 1 1 by simp [theta,mono,Slot.v]]
      exact Submodule.add_mem _ (mono_mem (by unfold rectB; decide)) (mono_mem (by unfold rectB; decide))
    have yξ : (X 1 * xi : Poly a b) ∈ span a b (rectB 1 1 1 0) := by
      rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
      apply shift_mem xi_mem
      unfold rectB; intros; omega
    rw [k]
    exact Submodule.add_mem _ (Submodule.add_mem _ (span_mul xη h (by unfold rectB; intros; omega))
      (span_mul th rD (by unfold rectB; intros; omega))) (span_mul yξ vD (by unfold rectB; intros; omega))
  have e : M G (next S.B r * residue D D) = M G (coeffs S.B r * (wz*Z)) := by
    rw [← test_v H r zd,← CharTwo.add_eq_zero,← map_add,← mul_add]
    rcases H with L|C
    · exact test_next L.vanB m (dvd_add (residue_dvd rfl) (dvd_mul_right _ _))
        (by unfold testB; intros; omega)
    · simp [next,zero_tail S.B C.dimB]
  have z : M G (coeffs S.B r * rho D) = 0 :=
    free_target G (span_mul (coeffB_mem H r) rD (by unfold faceB rectB; intros; omega))
  have z' : M G (coeffs S.B r * (X 0 * eta * Z)) = 0 := by
    have t : X 0 * eta * Z ∈ span a b (fun _ _ s t => s<a ∧ t≤b) := by
      rw [show (X 0 * eta : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 by simp [mono,eta,mul_add],add_mul]
      exact Submodule.add_mem _ (shift_mem zd (by intros; omega)) (shift_mem zd (by intros; omega))
    exact free_target G (span_mul (coeffB_mem H r) t (by unfold faceB; intros; omega))
  rw [diff,eval_step (stopB H),e,sym,mul_add,map_add,z,add_zero]
  rw [← map_add,← add_zero (M G (_ * _ * _)),← z',← map_add]
  congr 1
  change coeffs S.B r * D + _ = X 1 * coeffs S.B r * B + _
  unfold D eta wz
  rw [← bz]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

#print axioms diff_B_top
end
end Harborth.ThreeOdd47.Slot.First
