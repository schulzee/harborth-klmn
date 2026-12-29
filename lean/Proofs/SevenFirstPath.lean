import SevenFirstLeading
import SevenMomentDefs
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.ResidueDouble
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}

variable (D : Data K 7 (2*d)) (C : Coeff K 3 d 2)
variable (A : Horiz K d) (r : Fin 7)
  (splitD : ∀ a i b j, D.lift a i b j = A a b j + D.matrix r i b j)
  (hd : 5 ≤ d) (deg : ∀ v, Deg (d-3) (fun u => topH C u v))

include splitD in
lemma quad_split (W : Func K) :
    D.quad D.lift W =
      (∑ a, ∑ j, ∑ b, lagrangeWeight D.x a * lagrangeWeight D.u j *
        lagrangeWeight D.x b * A a b j *
        ∑ i, lagrangeWeight D.u i * W (D.u i) (D.x a) (D.u j) (D.x b)) +
      ∑ i, ∑ j, ∑ b, lagrangeWeight D.u i * lagrangeWeight D.u j *
        lagrangeWeight D.x b * D.matrix r i b j *
        ∑ a, lagrangeWeight D.x a * W (D.u i) (D.x a) (D.u j) (D.x b) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,splitD,mul_add,add_mul,sum_add_distrib,mul_sum]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_comm_cycle]
    exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
  · rw [Tri.interchange]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

def term (p q k l : ℕ) :=
  D.quad D.lift (fun u s v y => eval C u s v y * u^p * s^k * v^q * y^l)

variable [CharP K 2]
include splitD hd deg
lemma term_eq (p q k l : ℕ) (hp : p < d) (hk : k ≤ 2) :
    term D C p q k l =
      (∑ a, ∑ j, ∑ b, lagrangeWeight D.x a * lagrangeWeight D.u j *
        lagrangeWeight D.x b * A a b j * ((if p+1=d then D.x a * pStrip C (D.x a) (D.u j) else 0) *
        D.x a^k * D.u j^q * D.x b^l)) +
      ∑ i, ∑ j, ∑ b, lagrangeWeight D.u i * lagrangeWeight D.u j *
        lagrangeWeight D.x b * D.matrix r i b j *
        ((if k=2 then topH C (D.u i) (D.u j) else 0) * D.u i^p * D.u j^q * D.x b^l) := by
  rw [term,quad_split D A r splitD]
  congr 1
  · refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
    rw [← col_moment D C hd deg p hp _ _ (D.x b)]
    simp only [sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
    rw [← row_moment D C _ _ (D.x b) k hk]
    simp only [sum_mul,mul_sum]
    exact sum_congr rfl fun a _ => by ring

lemma term_zero (p q k l : ℕ) (hp : p+1 < d) (hk : k ≤ 1) : term D C p q k l = 0 := by
  rw [term_eq D C A r splitD hd deg p q k l (by omega) (by omega)]
  simp [hp.ne,show k ≠ 2 by omega]

lemma term_top (mom : SevenMoment.Moments D.x D.u D.matrix r (topH C))
    (q k : ℕ) (hq : q+1 < d) (hk : k ≤ 2) :
    term D C (d-1) q k 0 + term D C q (d-1) k 0 =
    HH D A (fun s v => s * pStrip C s v * (s^k * v^q)) := by
  rw [term_eq D C A r splitD hd deg _ _ _ _ (by omega) hk,
    term_eq D C A r splitD hd deg _ _ _ _ (by omega) hk]
  simp only [if_pos (show d-1+1=d by omega),if_neg hq.ne,zero_mul,mul_zero,
    sum_const_zero,zero_add,pow_zero,mul_one,add_assoc]
  have hz := SevenMoment.difference mom q hq
  conv_rhs => rw [← add_zero (HH D A _)]
  congr 1
  · simp only [HH,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]
  · split
    · rw [← hz]
      simp only [SevenMoment.VV,← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring
    · simp

end
end Harborth.BasePaper.Spoke.Seven

