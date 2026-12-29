import Even47StripTestBox
import Even47Strips

namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Cube Limits
noncomputable section
variable {a d c t m e g b : ℕ} {D : B1 a d}
set_option maxHeartbeats 1000000

/-- A short first slot removes all conditions on the target powers. -/
theorem col_short (f : col D c) (hm : m+2 ≤ 2*d) (he : e < a) (g b : ℕ) :
    viaSum D (fun i p q r => gridValue f.val (s p) r q *
      u i ^ m * s p ^ e * u q ^ g * s r ^ b) = 0 := by
  rw [via_free]
  have v (i : A d) (q : A d) (r : A a) :
      ∑ p, weight (s (d:=d)) p * (gridValue f.val (s p) r q *
        u i ^ m * s p ^ e * u q ^ g * s r ^ b) = 0 := by
    rw [← mul_zero (u (a:=a) i ^ m * u q ^ g * s r ^ b),
      ← grid_free s s_injective f.val r q he,mul_sum]
    apply sum_congr rfl; intro p _
    ring
  have h (p : A a) (q : A d) (r : A a) :
      ∑ i, weight (u (a:=a)) i * (gridValue f.val (s p) r q *
        u i ^ m * s p ^ e * u q ^ g * s r ^ b) = 0 := by
    rw [← mul_zero (gridValue f.val (s p) r q * s p ^ e * u q ^ g * s r ^ b),
      ← free (u_injective (a:=a) (d:=d)) hm,mul_sum]
    apply sum_congr rfl; intro i _
    ring
  simp only [v,h,horizontal,vertical,mul_zero,sum_const_zero,zero_add]

theorem row_short (f : row D t) (he : e+2 ≤ 2*a) (hm : m < d) (g b : ℕ) :
    viaSum D (fun i p q r => gridValue f.val (u i) r q *
      u i ^ m * s p ^ e * u q ^ g * s r ^ b) = 0 := by
  rw [via_free]
  have v (p : A a) (q : A d) (r : A a) :
      ∑ i, weight (u (a:=a)) i * (gridValue f.val (u i) r q *
        u i ^ m * s p ^ e * u q ^ g * s r ^ b) = 0 := by
    rw [← mul_zero (s (d:=d) p ^ e * u q ^ g * s r ^ b),
      ← grid_free u u_injective f.val r q hm,mul_sum]
    apply sum_congr rfl; intro i _
    ring
  have h (i : A d) (q : A d) (r : A a) :
      ∑ p, weight (s (d:=d)) p * (gridValue f.val (u i) r q *
        u i ^ m * s p ^ e * u q ^ g * s r ^ b) = 0 := by
    rw [← mul_zero (gridValue f.val (u i) r q * u i ^ m * u q ^ g * s r ^ b),
      ← free (s_injective (a:=a) (d:=d)) he,mul_sum]
    apply sum_congr rfl; intro p _
    ring
  simp only [v,h,horizontal,vertical,mul_zero,sum_const_zero,zero_add]

theorem col_bound (ha : 0 < a) (f : col D c) (he : e < a)
    (h : m+3 ≤ 2*d ∨ (g+1 < d+c ∧ b < a+c)) :
    viaSum D (fun i p q r => gridValue f.val (s p) r q * (u i + u q) *
      u i ^ m * s p ^ e * u q ^ g * s r ^ b) = 0 := by
  rcases h with h|h
  · have z := congrArg₂ (· + ·) (col_short f (m:=m+1) (by omega) he g b)
      (col_short f (m:=m) (by omega) he (g+1) b)
    rw [← via_add,zero_add] at z
    refine Eq.trans (congrArg (viaSum D) ?_) z
    funext i p q r
    simp only [pow_succ]; ring
  · exact col_z ha f m he h.1 h.2

theorem row_bound (ha : 0 < a) (f : row D c) (hm : m < d)
    (h : e+3 ≤ 2*a ∨ (g < d+c ∧ b+1 < a+c)) :
    viaSum D (fun i p q r => gridValue f.val (u i) r q * (s p + s r) *
      u i ^ m * s p ^ e * u q ^ g * s r ^ b) = 0 := by
  rcases h with h|h
  · have z := congrArg₂ (· + ·) (row_short f (e:=e+1) (by omega) hm g b)
      (row_short f (e:=e) (by omega) hm g (b+1))
    rw [← via_add,zero_add] at z
    refine Eq.trans (congrArg (viaSum D) ?_) z
    funext i p q r
    simp only [pow_succ]; ring
  · exact row_w ha f e hm h.1 h.2

#print axioms col_bound
#print axioms row_bound
end
end Harborth.Even47.Ordered
