import TwoEven47GridValue
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {f : Vec a d j} {v : Small a d j}

theorem lead_eval (h : Normal f v) (p r : A a) (q t : A d) :
    Red (value f p q (.inl r)) (lead v q p t r) := by
  simp only [lead,Finset.sum_apply]
  apply Red.sum; intro i _
  have z := ((((h i).mul ((Red.const (s p)).pow i.1.val)).mul
    ((Red.const (u q)).pow i.2.1.val)).mul ((Red.const (s r)).pow i.2.2.val)).mul
      (eps_red.pow (i.2.2.val-a))
  convert z using 1
  · change f i * emb a d (s p) ^ i.1.val * emb a d (u q) ^ i.2.1.val *
      (eps (K a d) * emb a d (s r)) ^ i.2.2.val = _
    have eq : eps (K a d)^i.2.2.val =
        eps (K a d) ^ min i.2.2.val a * eps (K a d)^(i.2.2.val-a) := by
      rw [← pow_add,show min i.2.2.val a + (i.2.2.val-a) = i.2.2.val by omega]
    rw [mul_pow,eq]; unfold emb; ring
  by_cases m : i.2.2.val ≤ a
  · simp [m,mono,Nat.sub_eq_zero_of_le m]; ring
  simp [m,zero_pow (by omega : i.2.2.val-a ≠ 0)]

theorem wide_eval (h : Normal f v) (p r : A a) (q t : A d) :
    Red (eps (K a d)^a * emb a d (u t) ^ (a+d-1) * value f p q (.inr t))
      (wide v q p t r) := by
  simp only [wide,Finset.sum_apply,value,mul_sum]
  apply Red.sum; intro i _
  have z := ((((h i).mul ((Red.const (s p)).pow i.1.val)).mul
    ((Red.const (u q)).pow i.2.1.val)).mul ((Red.const (u t)).pow (a+d-1-i.2.2.val))).mul
      (eps_red.pow (a-i.2.2.val))
  have k := i.2.2.isLt
  convert z using 1
  · change eps (K a d)^a * emb a d (u t) ^ (a+d-1) *
        (f i * emb a d (s p) ^ i.1.val * emb a d (u q) ^ i.2.1.val *
        (emb a d (u t))⁻¹ ^ i.2.2.val) = _
    have nz := (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne t)
    rw [inv_pow,pow_sub₀ _ nz (by omega : i.2.2.val ≤ a+d-1)]
    have eq : eps (K a d)^a = eps (K a d) ^ min i.2.2.val a * eps (K a d)^(a-i.2.2.val) := by
      rw [← pow_add,show min i.2.2.val a + (a-i.2.2.val) = a by omega]
    rw [eq]; unfold emb; ring
  by_cases m : a ≤ i.2.2.val
  · simp [m,mono,Nat.sub_eq_zero_of_le m]; ring
  simp [m,zero_pow (by omega : a-i.2.2.val ≠ 0)]

#print axioms lead_eval
#print axioms wide_eval
end
end Harborth.TwoEven47.Special
