import TwoEven47InjectSystem

/-! R95 Lemma 10.2, the exchange of the two column exponents. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V T : Tail a b}
set_option maxHeartbeats 700000

theorem start_delta_factor (e g y h : ℕ) :
    (xi : Poly a b) ∣ mono e y g h + mono g y e h := by
  have t := factor (X 0 : Poly a b) (X 2) e g e
  rw [show e+g-e = g by omega, min_eq_right (by omega)] at t
  rw [show mono e y g h + mono g y e h = ((X 0 : Poly a b)^e * (X 2)^g + (X 0)^g * (X 2)^e) * ((X 1)^y * (X 3)^h) by simp only [mono]; ring]
  exact dvd_mul_of_dvd_left t _

theorem start_exchange (reg : Regular G V) {e g y h : ℕ} (he : e < a) (hg : g < a)
    (hy : y < b) (hh : h ≤ b) :
    M G ((mono e h g y + mono g h e y) * V.r 0) =
    M G ((mono e y g h + mono g y e h) * V.r 0) := by
  have tx := factor (X 0 : Poly a b) (X 2) e g e
  have ty := factor (X 1 : Poly a b) (X 3) h y h
  rw [show e+g-e = g by omega,min_eq_right (by omega)] at tx
  rw [show h+y-h = y by omega,min_eq_right (by omega)] at ty
  have t : (wz : Poly a b) ∣ (mono e h g y + mono g h e y) + (mono e y g h + mono g y e h) := by
    rw [show (mono e h g y + mono g h e y) + (mono e y g h + mono g y e h) =
      ((X 0 : Poly a b)^e * (X 2)^g + (X 0)^g * (X 2)^e) *
        ((X 1)^h * (X 3)^y + (X 1)^y * (X 3)^h) by simp only [mono];ring]
    exact mul_dvd_mul tx ty
  obtain ⟨f,hf⟩ := t
  have high : wz*f ∈ span a b (fun x u s v => x < a ∧ s < a ∧ u ≤ b ∧ v ≤ b) := by
    rw [← hf]
    exact Submodule.add_mem _ (Submodule.add_mem _ (mono_mem (by omega)) (mono_mem (by omega)))
      (Submodule.add_mem _ (mono_mem (by omega)) (mono_mem (by omega)))
  have box : f ∈ span a b (tbox a b 0) := by
    rw [span_iff]
    intro m hm
    have h0 := quotient_bound high m hm 0 a (by intros; omega)
    have h1 := quotient_bound high m hm 1 b (by intros; omega)
    have h2 := quotient_bound high m hm 2 a (by intros; omega)
    have h3 := quotient_bound high m hm 3 b (by intros; omega)
    exact ⟨h2,h3,Or.inl ⟨rfl,h0,h1⟩⟩
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← add_mul,hf,mul_right_comm]
  exact reg.van 0 f box

#print axioms start_exchange

end
end Harborth.TwoEven47.Inject
