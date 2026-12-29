import TwoEven47DescentHalf
import TwoEven47InjectSystem

/-! R95 Lemma 10.4. The strict half avoids the fixed maximal monomial,
and the two full summands each exclude it by a different mixed bound. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K)
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b} {U : Tail a b} {D Z : Poly a b}
set_option maxHeartbeats 1000000

theorem half_orth (sym : rev D = D) (alt : diag D = 0)
    (hd : D ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-2))
    (hc : center U D ∈ central a b)
    (hu : U.r 0 ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-1))
    (hz : Z ∈ four a b (2*a-1) (2*b-1) (a+b-1) (a+b-2))
    (add : U.r 0 + Z ∈ central a b) (test : M G (wz * D * Z) = 0)
    (rest : ∀ x < a, ∀ y < b, ∀ s < a, ∀ t < b,
      ¬(x+1=a ∧ y+1=b ∧ s+1=a ∧ t+1=b) → M G (wz * D * mono x y s t) = 0) :
    ∃ N, D = N + rev N ∧ N ∈ span a b (fun x _ s _ => x+s+2 ≤ 2*a) ∧
      xi * X 1 * D * N ∈ four a b (4*a-2) (4*b-2) (2*(a+b)-2) (2*(a+b)-2) ∧
      M G (wz * D * N) = 0 := by
  have symC : rev (center U D) = center U D := by
    have e (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add (rename flip) _ _
    rw [center,e,e,sym,rev_rev,add_comm (rev _)]
  have altC : diag (center U D) = 0 := by
    have e (f g : Poly a b) : diag (f+g) = diag f + diag g := map_add (rename ![0,1,0,1]) _ _
    rw [center,e,e,alt,diag_rev,CharTwo.add_self_eq_zero,add_zero]
  unfold central at hc add
  unfold four at hd hu hz
  obtain ⟨C,hC,e⟩ := split_half_strict hc symC altC
  let N := U.r 0 + C
  have hN : N ∈ four a b (2*a-1) (2*b-1) (a+b-1) (a+b-1) :=
    Submodule.add_mem _ (span_mono (by intros;omega) hu) (span_mono (by intros;omega) hC)
  unfold four at hN
  refine ⟨N,?_,span_mono (by intros;omega) hN,?_,?_⟩
  · unfold N
    rw [show rev (U.r 0+C) = rev (U.r 0)+rev C from map_add (rename flip) _ _,
      add_add_add_comm,←e,center,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  · have w : (xi * X 1 : Poly a b) ∈ span a b (fun x y s t =>
        x+s=1 ∧ y+t=1 ∧ x+t ≤ 1 ∧ y+s ≤ 2) := by
      rw [show (xi * X 1 : Poly a b) = mono 1 1 0 0 + mono 0 1 1 0 by simp [mono,xi];ring]
      exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))
    unfold four
    exact span_mul (span_mul (R:=fun x y s t =>
      x+s < 2*a ∧ y+t < 2*b ∧ x+t+1 < a+b ∧ y+s < a+b)
      w hd (by intros;omega)) hN (by intros;omega)
  · let P : Pred := fun x y s t => ¬(x+1=a ∧ y+1=b ∧ s+1=a ∧ t+1=b)
    have h : U.r 0 + Z ∈ span a b P :=
      Submodule.add_mem _ (span_mono (by unfold P;intros;omega) hu)
        (span_mono (by unfold P;intros;omega) hz)
    have mid : M G (wz * D * (U.r 0 + Z)) = 0 := by
      apply span_test (span_both add h)
      rintro x y s t ⟨⟨hx,hy,hs,ht⟩,hn⟩
      exact rest x hx y hy s hs t ht hn
    have tail : M G (wz * D * C) = 0 := by
      apply span_test hC
      rintro x y s t ⟨⟨hx,hy,hs,ht⟩,hn⟩
      exact rest x hx y hy s hs t ht (by omega)
    rw [mul_add,map_add,test,add_zero] at mid
    unfold N
    rw [mul_add,map_add,mid,tail,add_zero]

#print axioms half_orth
end
end Harborth.TwoEven47.Inject
