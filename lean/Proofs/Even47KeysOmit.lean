import Even47KeysBands
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000
variable {U : ℕ → Slot a d} {j : ℕ} {ha : 0 < a}
open Harborth.EvenStage.General

theorem low_atom {n : ℕ} (hn : n < d) (hp : p < d) (m : ℕ) (b : A d) :
    (∑ k, weight u k * u k ^ p * atomPart m n (u k) (u b) : K a d) = 0 := by
  have h := atom_moment (by omega : p+2 ≤ 2*d) m n 0 (u (a:=a) b)
  simp only [pow_zero,mul_one] at h
  rw [h]
  cases m with
  | zero => exact Compare.threshold u_injective _ _ _ (by omega)
  | succ m =>
    rw [Compare.shorten u_injective,show n+p-m-(2*d-1)=0 by omega];simp

theorem low_factor (sh : Shape i J) {n : ℕ} (hn : n < d) (m : ℕ)
    (r : A a) (b : A d) (t : A a) :
    ∑ k, weight u k * (rowTail a d J k r b t * columnFactor a d m n k r b t) = 0 := by
  conv_lhs => rw [← restore sh.box]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero;intro z hz
  by_cases nz : decode a d z J = 0
  · simp [nz]
  have ch := sh.caps z.u z.v
  have caps := ch.bounds (s:=z.s) (y:=z.y) nz
  rw [rowTail_mono z (by omega)]
  by_cases hp : z.u < d
  · rw [← mul_zero (decode a d z J * tailAtom a (s r) (s t) z.s * u b ^ z.v * s t ^ z.y),
      ← low_atom hn hp m b,mul_sum]
    apply sum_congr rfl; intro k _;unfold columnFactor;ring
  obtain ⟨c,_,_,_,w⟩ := ch.high (s:=z.s) (y:=z.y) nz (by decide : 0 < 1) (by omega)
  have := w.aCap
  simp only [tail_low (s (d:=d) r) (s t) (by omega : z.s ≤ a),mul_zero,zero_mul,sum_const_zero]

theorem omit_low (D : B1 a d) (sh : Shape i J) {n : ℕ} (hn : n < d) (m : ℕ) :
    transferH D (rowTail a d J) (columnFactor a d m n * bandSlot a d n J) = 0 := by
  have eq (r : A a) (b : A d) (t : A a) :
      (∑ k, weight u k * (wSlot a d * Yslot a d * rowTail a d J *
        (columnFactor a d m n * bandSlot a d n J) : Slot a d) k r b t) = 0 := by
    rw [← mul_zero ((s r+s t)*s t*band J n r b t),← low_factor sh hn m r b t,mul_sum]
    apply sum_congr rfl;intro k _
    simp only [Pi.mul_apply,wSlot,Yslot,bandSlot,LinearMap.coe_mk,AddHom.coe_mk];ring
  simp only [transferH,HH,Limits.horizontal,eq,mul_zero,sum_const_zero]

#print axioms omit_low
end
end Harborth.Even47.Ordered
