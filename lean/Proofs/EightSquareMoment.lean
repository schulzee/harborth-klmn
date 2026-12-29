import EightSquareTransport
import EightStrip
namespace Harborth.EvenStage.Eight.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 900000

variable (D : Data K (2*m+1) 8) (J : Arr K m)

lemma commute {A B C E G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype G]
    (f : A → B → C → E → G → K) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ g, f a b c e g) =
      ∑ b, ∑ c, ∑ e, ∑ g, ∑ a, f a b c e g := by
  rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun e _ => sum_comm

def wMoment {n : ℕ} (x : Fin n → K) (p : ℕ) :=
  ∑ a, lagrangeWeight x a * x a ^ p

lemma col (s v y : K) (p : ℕ) (hp : p ≤ 1) :
    (∑ i, lagrangeWeight D.u i * D.u i ^ p * eval J (D.u i) s v y) = 0 := by
  simp only [eval,OrderOne.Shift.val,mul_sum]
  rw [commute]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ =>
    sum_eq_zero fun h _ => ?_
  have hf := f.isLt
  rw [← mul_zero (J f g e h * v ^ g.val * s ^ e.val * y ^ h.val),
    ← show (∑ i, lagrangeWeight D.u i * D.u i ^ (p+f.val)) = 0 by
      rw [power_sum D.hu _ (by omega),if_neg (by omega)],mul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring

lemma row (u v y : K) (k : ℕ) :
    (∑ a, lagrangeWeight D.x a * D.x a ^ k * eval J u (D.x a) v y) =
    ∑ f, ∑ g, ∑ e, ∑ h, wMoment D.x (k+e.val) *
      (J f g e h * u^f.val * v^g.val * y^h.val) := by
  simp only [eval,OrderOne.Shift.val,mul_sum]
  rw [commute]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun h _ => ?_
  rw [wMoment,sum_mul]
  exact sum_congr rfl fun a _ => by rw [pow_add]; ring

lemma low_row (u v y : K) (k : ℕ) (hk : k+1 < m) :
    (∑ a, lagrangeWeight D.x a * D.x a ^ k * eval J u (D.x a) v y) = 0 := by
  rw [row]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ =>
    sum_eq_zero fun h _ => ?_
  rw [wMoment,power_sum D.hx _ (by omega),if_neg (by omega),zero_mul]

lemma top (hm : 4 ≤ m) (u v y : K) :
    (∑ a, lagrangeWeight D.x a * D.x a ^ (m-1) * eval J u (D.x a) v y) = strip J (m+1) u v y := by
  rw [row,strip]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun h _ => ?_
  rw [wMoment,power_sum D.hx _ (by omega)]
  split_ifs <;> first | omega | simp

lemma next (u v y : K) :
    (∑ a, lagrangeWeight D.x a * D.x a ^ m * eval J u (D.x a) v y) =
       strip J m u v y + wMoment D.x (2*m+1) * strip J (m+1) u v y := by
  rw [row]
  simp only [strip,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun h _ => ?_
  by_cases he : e.val = m+1
  · rw [he,if_pos rfl,if_neg (by omega),zero_add,show m+(m+1)=2*m+1 by omega]
  rw [if_neg he,mul_zero,add_zero,wMoment,power_sum D.hx _ (by omega)]
  split_ifs <;> first | omega | simp

end
end Harborth.EvenStage.Eight.Square

