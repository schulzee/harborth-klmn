import TwoEven47DescentChange
import TwoEven47HalfCalc
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000
variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem Strong.mixed (H : Strong G T) (d i : ℕ) (E : Poly a b)
    (h : E ∈ span a b (fun x y s t => x<a+i+d ∧ y<b+i+d ∧ s+d<a ∧ t+d<b)) :
    M G (wz * T.r i * E) = 0 := by
  induction d generalizing i E with
  | zero => exact H.van i E h
  | succ d ih =>
    have z : M G (wz * T.e i * E) = 0 := by
      apply free_target
      rw [mul_assoc]
      have k : T.e i * E ∈ span a b (fun _ _ s t => s+2<2*a ∧ t+2<2*b) :=
        span_mul (H.size i) h (by unfold dim; intros;omega)
      exact span_mul wzSmall k (by intros;omega)
    rw [T.recurs i,mul_add,add_mul,map_add,z,zero_add,
      show wz * (v * T.r (i+1)) * E = wz * T.r (i+1) * (v * E) by ac_rfl]
    apply ih
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    exact shift_mem h (by intros;omega)

theorem Next.orth (H : Next G T J) (e : J = T.r 0 + rev (T.r 0)) :
    M G (wz * J * T.r 0) = 0 := by
  have m : M G (wz * T.r 0 * rev (T.r 0)) = 0 := by
    have h : rev (T.r 0) ∈ span a b (fun x y s t => grade a b 1 s t x y) :=
      span_rev (H.toStrong.r_mem 0) (by intros;assumption)
    apply span_test h
    rintro x y s t ⟨d,k⟩
    exact H.toStrong.mixed d 0 _ (mono_mem (by omega))
  have r : M G (wz * rev (T.r 0)^2) = 0 := by
    have h : rev (T.r 0) ∈ span a b (fun _ _ s t => s+1<a ∧ t+1<b) :=
      span_rev (H.toStrong.r_mem 0) (by rintro _ _ _ _ ⟨d,k⟩;omega)
    have k : rev (T.r 0)^2 ∈ span a b (fun _ _ s t => s+2<2*a ∧ t+2<2*b) := by
      rw [sq]; exact span_mul h h (by intros;omega)
    exact free_target G (span_mul wzSmall k (by intros;omega))
  have q := H.equation.symm
  simp only [H.diagonal,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sum_const_zero] at q
  rw [e,CharTwo.add_sq,mul_add,map_add,r,add_zero] at q
  rw [e,mul_add,add_mul,map_add,mul_right_comm wz (rev _),m,add_zero,mul_assoc,←sq,q]
#print axioms Next.orth
