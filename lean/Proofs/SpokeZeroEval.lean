import SpokeBasisPoly
import SpokeZeroCoeff

namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Polynomial
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

theorem sp0 (p : Index a d h) (G : Grid K (2*a+1) (2*d))
    (u : Grid.Term (2*a+1) (2*d)) (z : K) :
    (sp p G u z).coeff 0 = e0 p (G.w u) z := by
  rw [sp,poly_const,poly_const,(pow_linear z _).1,coeff_X_pow,coeff_C_zero]
  by_cases t : p.k ≤ h
  · simp [e0,t,Nat.sub_eq_zero_of_le t]
  · simp [e0,t,show 0 ≠ p.k-h by omega]

theorem sp1 (p : Index a d h) (G : Grid K (2*a+1) (2*d))
    (u : Grid.Term (2*a+1) (2*d)) (z : K) :
    (sp p G u z).coeff 1 = e1 p G u z := by
  rw [sp,mul_one_coeff,mul_one_coeff,(pow_linear z _).1,(pow_linear z _).2,
    coeff_X_pow,coeff_X_pow,coeff_C_zero,coeff_C]
  by_cases t : p.k ≤ h
  · simp [e1,t,Nat.sub_eq_zero_of_le t]
  · have m : 1 = p.k-h ↔ p.k = h+1 := by omega
    simp [e1,t,show 0 ≠ p.k-h by omega,m,ite_mul]

theorem gp0 [CharP K 2] (p : Index 1 d h) (x y : K) (hx : x ≠ 0) (ne : y ≠ x) :
    (gp p x y).coeff 0 = g0 p x y := by
  have nz : y/x+1 ≠ 0 := by
    rw [← CharTwo.sub_eq_add]
    exact sub_ne_zero.mpr (fun he => ne ((div_eq_iff hx).mp he |>.trans (one_mul _)))
  rw [gp,poly_const,coeff_X_pow,coeff_C_zero]
  rcases lt_trichotomy p.k h with lt|eq|gt
  · simp [g0,lt,show 0 ≠ h-p.k by omega]
  · simp only [gg,g0,eq,lt_self_iff_false,if_false,if_true,Nat.sub_self,one_mul]
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ nz)]
    have hj := p.hj
    by_cases l : p.j ≤ d
    · simp [min_eq_left l,Nat.sub_eq_zero_of_le l]
    · rw [show p.j = d+1 by omega]
      simp [pow_succ]
      field_simp
  · have eq : p.k = h+1 := by have := p.k_le; omega
    obtain ⟨lo,hi⟩ := p.high gt
    rw [if_pos (show 0 = h-p.k by omega),one_mul]
    rw [g0,if_neg gt.not_gt,if_neg gt.ne']
    simp only [gg,eq,Nat.sub_eq_zero_of_le hi,pow_zero,mul_one]
    rw [pow_succ' (y/x+1),← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ nz),show x ^ p.j = x ^ (p.j-1) * x by
      rw [← pow_succ,Nat.sub_add_cancel lo]]
    field_simp
    ring

#print axioms sp0
#print axioms sp1
#print axioms gp0
end
end Harborth.BasePaper.Spoke
