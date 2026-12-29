import EightSquareMoment
import EightGaugeMoments
namespace Harborth.EvenStage.Eight.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 900000

variable (D : Data K (2*m+1) 8) (J : Arr K m)
variable (r : Fin (2*m+1)) (t : Fin 8)
    (hlift : D.lift = lift D.matrix (root r t))
include hlift

lemma reduce_path (p q k l : ℕ) (hp : p ≤ 1) :
    path D J p q k l = VV D r (fun u v y =>
      (∑ a, lagrangeWeight D.x a * D.x a^k * eval J u (D.x a) v y) * u^p * v^q * y^l) := by
  simp only [path,Data.quad,LinearMap.coe_mk,AddHom.coe_mk,hlift,lift_root,
    mul_add,add_mul,sum_add_distrib]
  rw [show (∑ a, ∑ b, ∑ i, ∑ j, lagrangeWeight D.x a * lagrangeWeight D.x b *
      lagrangeWeight D.u i * lagrangeWeight D.u j * (D.matrix a t b j - D.matrix r t b j) *
      (eval J (D.u i) (D.x a) (D.u j) (D.x b) * D.u i^p * D.u j^q * D.x a^k * D.x b^l)) = 0 by
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← mul_zero (lagrangeWeight D.x a * lagrangeWeight D.x b * lagrangeWeight D.u j *
        (D.matrix a t b j - D.matrix r t b j) * D.u j^q * D.x a^k * D.x b^l),
      ← col D J (D.x a) (D.u j) (D.x b) p hp,mul_sum]
    exact sum_congr rfl fun i _ => by ring,zero_add,Tri.interchange,VV_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [sum_mul,mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

lemma path_low (hm : 4 ≤ m) (fit : Fits D J) (p q k l : ℕ) (hp : p ≤ 1) (hk : k < m) :
    path D J p q k l = if k+1=m then
      VV D r (fun u v y => (u^2 * value (primary J) u y) * u^p * v^q * y^l) else 0 := by
  rw [reduce_path D J r t hlift p q k l hp]
  split
  · rw [show k=m-1 by omega]
    simp only [top D J hm,fit.strip_top]
  · simp [low_row D J _ _ _ k (by omega),VV_apply]

lemma path_high (hm : 4 ≤ m) (fit : Fits D J) (p q l : ℕ) (hp : p ≤ 1) (hl : l < m-2) :
    both D J p q m l = VV D r (fun u v y =>
      (strip J m u v y + wMoment D.x (2*m+1) * (u^2 * value (primary J) u y)) * u^p * v^q * y^l) := by
  rw [both,path_low D J r t hlift hm fit p q l m hp (by omega),if_neg (by omega),
    add_zero,reduce_path D J r t hlift p q m l hp]
  simp only [next D J,fit.strip_top]

end
end Harborth.EvenStage.Eight.Square

