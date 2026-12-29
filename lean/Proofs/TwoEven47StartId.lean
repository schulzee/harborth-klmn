import TwoEven47StartIdMove
import TwoEven47InjectAPI
import TwoEven47MaskRule
import TwoEven47EndDivisionSamples

/-! R95 Lemma 10.2. Derive the start identity for the sum system from Lemma 10.1. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V T : Tail a b}
set_option maxHeartbeats 700000

theorem col_switch (G : B1 a b) (f : Poly a b) (e y g h : ℕ) :
    col G (mono e y g h * f) = col G (mono e h g y * f) := by
  simp only [col_apply]
  refine sum_congr rfl fun i _ => congrArg (_ * ·)
    (sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_)
  simp only [tab_apply,map_mul,mono,map_pow,aeval_X]
  change _ * (s p ^ e * u i ^ y * s r ^ g * u i ^ h * _) =
    _ * (s p ^ e * u i ^ h * s r ^ g * u i ^ y * _)
  ring

theorem start_id (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hd : D ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-1)) (hv : Vanish G D)
    (diagD : diag D = 0) (reg : Regular G V) (ht : T.r 0 = U.r 0 + V.r 0)
    (h1 : ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
      M G ((mono e y g h + mono g y e h) * D) = M G ((mono e y g h + mono g y e h) * U.r 0))
    (h2 : ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
      M G ((mono e h g y + mono g h e y) * rev D) = M G ((mono e h g y + mono g h e y) * V.r 0)) : Start G T (D + rev D) := by
  intro e he g hg h hh y hy
  let δ : Poly a b := mono e y g h + mono g y e h
  have div : xi ∣ δ := start_delta_factor _ _ _ _
  have sym := Division.col_rev G (f := mono e y g h * D) (shift_mem hd (by intros;omega))
    (by rw [diag,map_mul,← diag,← diag,diagD,mul_zero])
  rw [rev,map_mul,← rev,rev_mono,← rev,col_switch G _ g h e y] at sym
  have applyR : R G (δ * D) = col G (δ * D) := by
    obtain ⟨q,hq⟩ := div
    rw [hq]
    exact R_col G hv q
  have high : δ * D ∈ four a b (4*a-2) (4*b-2) (2*a+2*b-2) (2*a+2*b-2) := by
    unfold δ
    rw [add_mul]
    exact Submodule.add_mem _ (shift_mem hd (by intros;omega)) (shift_mem hd (by intros;omega))
  have t := mask_all G high
  have vr : rev (δ * D) = (mono e h g y + mono g h e y) * rev D := by
    unfold δ
    rw [rev,map_mul,map_add,← rev,rev_mono,← rev,rev_mono,add_comm]
    rfl
  rw [vr] at t
  calc
    _ = col G (δ * D) := by
      unfold δ
      rw [add_mul,add_mul,map_add,map_add,mul_comm D,mul_comm (rev D),sym,add_comm]
    _ = _ := by
      rw [← applyR,t,ht,mul_add,map_add,h2 e he g hg h hh y hy,start_exchange reg he hg hy hh]
      exact congrArg (· + _) (h1 e he g hg h hh y hy)

#print axioms start_id

end
end Harborth.TwoEven47.Inject
