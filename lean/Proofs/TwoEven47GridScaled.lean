import TwoEven47GridResidues
import TwoEven47GridRaw
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {f : Vec a d j} {v : Small a d j} {n h : ℕ}

theorem scale_a (k : Normal f v) (lo : 2*a-1 ≤ n+h) (p r : A a) (q : A d) :
    Red (eps (K a d)^n * (weight labA (.inl r) * labA (.inl r)^h * value f p q (.inl r)))
      (uProd a d * 0^(n+h-(2*a-1)) * (weight s r * s r ^ h * lead v q p q r)) := by
  have z := (((eps_red.pow (n+h-(2*a-1))).mul (leadA (d:=d) r)).mul
    ((Red.const (s r)).pow h)).mul (lead_eval k p r q q)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel lo,pow_add] at z
  convert z using 1
  · simp only [labA,Sum.elim_inl,mul_pow,emb];ring
  ring

theorem scale_b (k : Normal f v) (lo : a ≤ n) (hh : h ≤ a+d-1) (p : A a) (q t : A d) :
    Red (eps (K a d)^n * (weight labA (.inr t) * labA (.inr t)^h * value f p q (.inr t)))
      (uProd a d * 0^(n-a) * (weight u t * u t ^ (a+d-1-h) * wide v q p t p)) := by
  have z := (((eps_red.pow (n-a)).mul (leadB (a:=a) t)).mul
    (((Red.const (u t)).inv (u_ne t)).pow (h+(a+d-1)))).mul (wide_eval k p p q t)
  convert z using 1
  · change eps (K a d)^n * (weight labA (.inr t) * (emb a d (u t))⁻¹ ^ h *
        value f p q (.inr t)) = _
    rw [pow_add _ h,inv_pow _ (a+d-1)]
    conv_lhs => lhs; rw [← Nat.sub_add_cancel lo,pow_add]
    have nz := (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne t)
    field_simp
  rw [inv_pow,← mul_assoc,← mul_assoc]
  have eq : u (a:=a) t ^ (2*(a+d)-2) * (u t ^ (h+(a+d-1)))⁻¹ = u t ^ (a+d-1-h) := by
    rw [← pow_sub₀ _ (u_ne t) (by omega),show 2*(a+d)-2-(h+(a+d-1))=a+d-1-h by omega]
  rw [← eq];ring

#print axioms scale_a
#print axioms scale_b
end
end Harborth.TwoEven47.Special
