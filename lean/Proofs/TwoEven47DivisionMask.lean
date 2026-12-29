import TwoEven47DivisionMove
import TwoEven47InjectReflected
import TwoEven47MaskRule

/-! R95 Lemma 8.2(c) and (8.13). -/
namespace Harborth.TwoEven47.Inject.Division
open Harborth.Even47 (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem cross (H : Regular G T) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    M G (wz * shift T i * rev (shift T j)) = 0 := by
  have h : rev (shift T j) ∈ span a b (fun x y s t =>
      ∃ d, s+j+d<a ∧ t+d<b ∧ x<a+d ∧ y<b+d) :=
    span_rev (shift_bound H j) (by intros; assumption)
  rw [show shift T i = ∑ l ∈ Ico i (a+b+1),
    (l-1).choose (i-1) • (mono (l-i) l 0 0 * T.r l) by rw [shift,if_neg hi.ne']]
  simp only [mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l hl => ?_
  have ll := (mem_Ico.mp hl).1
  suffices M G (wz * (mono (l-i) l 0 0 * T.r l) * rev (shift T j)) = 0 by
    rw [this,nsmul_zero]
  apply span_test h
  rintro x y s t ⟨d,p⟩
  have e (l x y s t : ℕ) :
      M G (wz * T.r l * mono x y s t) =
      phi G T ⟨l,x,y+1,s,t⟩ + phi G T ⟨l,x,y,s,t+1⟩ := by
    rw [phi,phi,← map_add]
    congr 1
    simp only [mono,wz,xi,pow_succ]; ring
  rw [show wz * (mono (l-i) l 0 0 * T.r l) * mono x y s t =
      wz * T.r l * (mono (l-i) l 0 0 * mono x y s t) by ac_rfl,
    mono_mul,zero_add,zero_add,e,many_steps H (j:=d) (by omega) (by omega),
    many_steps H (l:=l) (j:=d) (by omega) (by omega),
    show t+1+d=t+d+1 by omega,← e]
  exact H.van _ _ (mono_mem (by unfold tbox; omega))

theorem free_rev (H : Regular G T) (hj : 0 < j)
    (h : f ∈ span a b (fun _ _ s t => s<a ∧ t<b)) :
    M G (xi * X 1 * f * rev (shift T j)) = 0 := by
  have m : xi * X 1 * f ∈ span a b (fun _ _ s t => s≤a ∧ t<b) := by
    rw [mul_assoc,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
    exact span_mul xi_mem (shift_mem (Q:=fun _ _ s t => s<a ∧ t<b) h
      (by intros; omega)) (by intros; omega)
  have q : rev (shift T j) ∈ span a b (fun _ _ s t => s+j<a ∧ t<b) :=
    span_rev (shift_bound H j) (by rintro _ _ _ _ ⟨d,p⟩; omega)
  exact free_target G (span_mul m q (by intros; omega))

theorem mask (H : Ready G T J) (hj : 2 ≤ j) :
    col G (J * (xi * X 3 * shift T j)) + test G T j (center T J) =
      test G T j (shift T 0) + test G T j (rev (shift T 0)) +
      M G (xi * X 1 * shift T 0 * rev (shift T j)) := by
  have m : xi * X 3 * shift T j ∈ span a b
      (fun x y s t => x+s+1 < 2*a ∧ y+t < 2*b ∧ x+t+1 < a+b ∧ y+s < a+b) := by
    have u : xi * X 3 ∈ span a b (fun x y s t => x+s=1 ∧ y=0 ∧ t=1) := by
      rw [mul_comm,show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
      exact shift_mem xi_mem (by intros; omega)
    exact span_mul u (shift_bound H.toRegular j) (by rintro _ _ _ _ _ _ _ _ _ ⟨_,_⟩; omega)
  have k : J * (xi * X 3 * shift T j) ∈ four a b (4*a-2) (4*b-2) (2*a+2*b-2) (2*a+2*b-2) :=
    span_mul (J_mem H) m (by intros; omega)
  have e := mask_rule G k (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have z : M G (xi * X 1 * (center T J + rev (T.r 0)) * rev (shift T j)) = 0 :=
    free_rev H.toRegular (by omega) (Submodule.add_mem _ (span_mono (by intros; omega) H.cen)
      (span_rev (r_mem H.toRegular 0) (by rintro _ _ _ _ ⟨d,p⟩; omega)))

  have r : rev (J * (xi * X 3 * shift T j)) =
      xi * X 1 * J * rev (shift T j) := by
    have v : rev (xi : Poly a b) = xi := by simp [rev,flip,xi,add_comm]
    rw [rev,map_mul,map_mul,map_mul,← rev,H.sym,← rev,v,rename_X,show flip 3=1 from rfl]
    unfold rev
    ring
  rw [r,show J * (xi * X 3 * shift T j) = xi * (X 3 * shift T j) * J by ring,
    R_col G H.vanJ] at e
  have l : J = center T J + rev (T.r 0) + T.r 0 := by rw [add_assoc,add_comm (rev _),← split_center]
  have p : M G (xi * X 1 * J * rev (shift T j)) = M G (xi * X 1 * T.r 0 * rev (shift T j)) := by
    rw [l,mul_add,add_mul,map_add,z,zero_add]
  have q : test G T j J + test G T j (center T J) =
      test G T j (T.r 0) + test G T j (rev (T.r 0)) := by
    unfold test
    rw [← map_add,← mul_add,center,← add_assoc J,CharTwo.add_self_eq_zero,zero_add,mul_add,map_add]
  rw [show J * (xi * X 3 * shift T j) = xi * (X 3 * shift T j) * J by ring,e,p,shift_zero,
    add_right_comm,← mul_assoc xi (X 3),← test,q]

#print axioms cross
#print axioms mask
end
end Harborth.TwoEven47.Inject.Division
