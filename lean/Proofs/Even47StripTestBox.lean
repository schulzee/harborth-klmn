import Even47StripTestMono

namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Cube Limits
noncomputable section
variable {a d c t m e g b : ℕ} {D : B1 a d}
set_option maxHeartbeats 1200000

/-- Multiply the retained wD by z and a monomial. The u exponent is free. -/
theorem col_z (ha : 0 < a) (f : col D c) (m : ℕ) (he : e < a)
    (hg : g+1 < d+c) (hb : b < a+c) :
    viaSum D (fun i p q r => gridValue f.val (s p) r q * (u i + u q) *
      u i ^ m * s p ^ e * u q ^ g * s r ^ b) = 0 := by
  have h := congrArg₂ (· + ·) (col_mono ha f (m+1) he (show g < d+c by omega) hb)
    (col_mono ha f m he hg hb)
  rw [← via_add,zero_add] at h
  refine Eq.trans (congrArg (viaSum D) ?_) h
  funext i p q r
  simp only [pow_succ]; ring

/-- Multiply the retained zB by w and a monomial. The s exponent is free. -/
theorem row_w (ha : 0 < a) (f : row D t) (e : ℕ) (hm : m < d)
    (hg : g < d+t) (hb : b+1 < a+t) :
    viaSum D (fun i p q r => gridValue f.val (u i) r q * (s p + s r) *
      u i ^ m * s p ^ e * u q ^ g * s r ^ b) = 0 := by
  have h := congrArg₂ (· + ·) (row_mono ha f (e+1) hm hg (show b < a+t by omega))
    (row_mono ha f e hm hg hb)
  rw [← via_add,zero_add] at h
  refine Eq.trans (congrArg (viaSum D) ?_) h
  funext i p q r
  simp only [pow_succ]; ring

def baseMon (z : Base a d) (i : A d) (p : A a) (q : A d) (r : A a) : K a d :=
  u i ^ z.1.2.val * s p ^ z.1.1.val * u q ^ z.2.2.val * s r ^ z.2.1.val

theorem col_box (ha : 0 < a) (f : col D c) (z : Base a d) :
    viaSum D (fun i p q r => u i ^ (d-1+c) * gridValue f.val (s p) r q *
      (u i + u q) * baseMon z i p q r) = 0 := by
  refine Eq.trans (congrArg (viaSum D) ?_)
    (col_z (e:=z.1.1.val) (g:=z.2.2.val) (b:=z.2.1.val)
      ha f (d-1+c+z.1.2.val) (by omega) (by omega) (by omega))
  funext i p q r
  simp only [baseMon,pow_add]; ring

theorem row_box (ha : 0 < a) (f : row D t) (z : Base a d) :
    viaSum D (fun i p q r => s p ^ (a-1+t) * gridValue f.val (u i) r q *
      (s p + s r) * baseMon z i p q r) = 0 := by
  refine Eq.trans (congrArg (viaSum D) ?_)
    (row_w (m:=z.1.2.val) (g:=z.2.2.val) (b:=z.2.1.val)
      ha f (a-1+t+z.1.1.val) (by omega) (by omega) (by omega))
  funext i p q r
  simp only [baseMon,pow_add]; ring

#print axioms col_z
#print axioms row_w
#print axioms col_box
#print axioms row_box
end
end Harborth.Even47.Ordered
