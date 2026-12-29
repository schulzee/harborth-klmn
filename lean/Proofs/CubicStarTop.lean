import CubicTop
import SpokeExtractMain
import SixColumnOrthogonal

namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.SixColumn Coupled Extract Finset
noncomputable section
variable {K : Type} [Field K] {h : ℕ}
set_option maxHeartbeats 1200000

def head7 (B : MatrixU K 5 4 h) (s v y : K) :=
  ∑ p, ∑ q, if fx p = 7 then B p q * s^ey p * v^fx q * y^ey q else 0

lemma colMoment {x : Fin 8 → K} (hx : Function.Injective x)
    (p q : Slot 5 4 3) (s v y : K) :
    ∑ j, wt x j * ((x j+v)*(EvenStage.term p (x j) s * EvenStage.term q v y)) =
      if p.1.val = 6 then s^p.2.val * EvenStage.term q v y else 0 := by
  trans ((∑ j, wt x j * x j ^ (p.1.val+1)) + v*(∑ j, wt x j * x j ^ p.1.val)) *
    (s^p.2.val * EvenStage.term q v y)
  · simp only [EvenStage.term,sum_mul,mul_sum,← sum_add_distrib,pow_succ]
    exact sum_congr rfl fun j _ => by ring
  have := p.1.isLt
  rw [wtMoment hx _ (by omega),wtMoment hx _ (by omega),if_neg (show p.1.val+1 ≠ 8 by omega)]
  split_ifs <;> first | omega | ring

lemma top_eq {x : Fin 8 → K} (hx : Function.Injective x)
    {B : MatrixU K 5 4 h} {C : Coeff K 5 4 3} (act : Active 3 B)
    (fac : ∀ u s v y, initial B u s v y = (u+v)*(s+y)*EvenStage.eval C u s v y)
    (s v y : K) : head7 B s v y = (s+y)*top C s v y := by
  trans ∑ j, wt x j * initial B (x j) s v y
  · simp only [initial,head7,mul_sum]
    rw [sum_comm (f:=fun j p => ∑ q, wt x j * (B p q * x j ^ fx p * s^ey p * v^fx q * y^ey q))]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm (f:=fun j q => wt x j * (B p q * x j ^ fx p * s^ey p * v^fx q * y^ey q))]
    refine sum_congr rfl fun q _ => ?_
    by_cases z : B p q = 0
    · simp [z]
    have hp := (act p q z).1
    have hl : fx p < 8 := by unfold fx; omega
    trans (∑ j, wt x j * x j ^ fx p) * (B p q * s^ey p * v^fx q * y^ey q)
    · rw [wtMoment hx _ hl]; split_ifs <;> first | omega | ring
    rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
  simp only [fac,EvenStage.eval,top,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← colMoment hx,← colMoment hx]
  simp only [← sum_sub_distrib,mul_sum,alt]
  exact sum_congr rfl fun _ _ => by ring
end
end Harborth.BasePaper.Spoke.Cubic
