import TwoEven47GridRational
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Polynomial
def peel (R : Tab a d) : Tab a d := fun q p t r =>
  divX (R q p t r) + C (s r * u t * (R q p t r).coeff 0)

variable {D : B1 a d} {L : Slot a d} {R : Tab a d}

def M (D : B1 a d) : Slot a d →ₗ[K a d] K a d where
  toFun J := ∑ p, ∑ q, ∑ r, ∑ t, w D p q r t * J q p t r
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def coeffs (R : Tab a d) (m : ℕ) : Slot a d := fun q p t r => (R q p t r).coeff m

theorem init_zero (h : rational D R L = 0) : M D (L * coeffs R 0) = 0 := by
  refine Red.eq_zero ?_ h
  apply Red.sum; intro p _
  apply Red.sum; intro q _
  apply Red.sum; intro r _
  apply Red.sum; intro t _
  have v := Red.one.add ((eps_red.mul (Red.const (s (d:=d) r))).mul (Red.const (u t)))
  simpa [coeffs,coeff_zero_eq_eval_zero,mul_assoc] using
    (((Red.const (w D p q r t * L q p t r)).mul (Red.poly (R q p t r))).mul
      (v.inv (by simp)))

lemma peel_frac (u v : K a d) (P : Polynomial (K a d)) :
    eps (K a d) * inc (divX P + C (u*v*P.coeff 0)) *
      (1 + eps (K a d) * emb a d u * emb a d v)⁻¹ =
    inc P * (1 + eps (K a d) * emb a d u * emb a d v)⁻¹ + emb a d (P.coeff 0) := by
  have nz : 1 + eps (K a d) * emb a d u * emb a d v ≠ 0 := by
    apply (Red.one.add ((eps_red.mul (Red.const u)).mul (Red.const v))).ne_zero
    simp
  have e : eps (K a d) * inc (divX P) + emb a d (P.coeff 0) = inc P := by
    simpa only [map_add,map_mul,eps,inc_emb] using congrArg inc (X_mul_divX_add P)
  rw [map_add,inc_emb,map_mul,map_mul,← e]
  field_simp
  ring_nf
  simp [show (2 : Ext a d) = 0 by exact CharP.cast_eq_zero _ 2]


theorem peel_zero (h : rational D R L = 0) : rational D (peel R) L = 0 := by
  apply mul_left_cancel₀ (tau_ne (K a d))
  rw [mul_zero,← add_zero (0 : Ext a d)]
  nth_rw 1 [← h]
  rw [← map_zero (emb a d),← init_zero h]
  simp only [rational,M,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,coeffs,map_sum,map_mul,peel,
    mul_sum,← sum_add_distrib]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  apply sum_congr rfl;intro r _
  apply sum_congr rfl;intro t _
  have z := peel_frac (s r) (u t) (R q p t r)
  simp only [map_mul] at z
  linear_combination emb a d (w D p q r t) * emb a d (L q p t r) * z

#print axioms init_zero
#print axioms peel_zero
end
end Harborth.TwoEven47.Positive
