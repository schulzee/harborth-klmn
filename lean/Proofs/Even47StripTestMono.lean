import Even47StripTest
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Cube Limits
noncomputable section
variable {a d c t j n m e g b : ℕ} {D : B1 a d}
set_option maxHeartbeats 1200000

theorem grid_free (x : A n → K a d) (hx : Function.Injective x)
    (v : U a d j × Fin n → K a d) (r : A a) (q : A d) (he : e < n) :
    ∑ p, weight x p * (gridValue v (x p) r q * x p^e) = 0 := by
  simp only [gridValue,sum_mul,mul_sum]
  rw [sum_comm]; apply sum_eq_zero; intro z _
  rw [sum_comm]; apply sum_eq_zero; intro k _
  rw [← mul_zero (s r ^ z.1.val * u q ^ z.2.val * v (z,k)),
    ← free hx (m:=k.val+e) (by omega),mul_sum]
  apply sum_congr rfl; intro p _
  rw [pow_add]; ring

theorem col_mono (ha : 0 < a) (f : col D c) (m : ℕ) (he : e < a)
    (hg : g < d+c) (hb : b < a+c) :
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
  simp only [v,vertical,mul_zero,sum_const_zero,add_zero]
  have h := col_test ha f ⟨e,he⟩ ⟨g,hg⟩ ⟨b,hb⟩
  rw [← mul_zero (∑ i, weight (u (a:=a)) i * u i ^ m),← h]
  unfold horizontal
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro i _
  ring

theorem row_mono (ha : 0 < a) (f : row D t) (e : ℕ) (hm : m < d)
    (hg : g < d+t) (hb : b < a+t) :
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
  simp only [v,horizontal,mul_zero,sum_const_zero,zero_add]
  have h := row_test ha f ⟨m,hm⟩ ⟨g,hg⟩ ⟨b,hb⟩
  rw [← mul_zero (∑ p, weight (s (d:=d)) p * s p ^ e),← h]
  unfold vertical
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro p _
  ring

#print axioms col_mono
#print axioms row_mono
end
end Harborth.Even47.Ordered
