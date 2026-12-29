import TenDefs
import SevenDivideDeriv
import SevenFirstMultiplier
import EvenScalarMoment
namespace Harborth.EvenStage.Ten.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1000000

open Polynomial in
lemma moment_next {n : ℕ} {x : Fin n → K} (hx : Function.Injective x) (hn : 2 ≤ n) :
    (∑ i, lagrangeWeight x i * x i ^ n) = ∑ i, x i := by
  let P : K[X] := ∏ i, (Polynomial.X - C (x i))
  have hP : P.IsMonicOfDegree (n) :=
    ⟨by simp [P],monic_prod_X_sub_C x Finset.univ⟩
  have hX : (Polynomial.X^(n) : K[X]).IsMonicOfDegree (n) := ⟨by simp,monic_X_pow _⟩
  have ht := IsMonicOfDegree.natDegree_sub_lt (by omega) hX hP
  have eq := coeff_top_eq_sum_lagrange hx (by omega) (P := Polynomial.X^(n)-P) (by omega)
  have ev (i) : P.eval (x i) = 0 := by
    simp only [P,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have nc : P.nextCoeff = -(∑ i, x i) := by
    unfold P
    rw [Monic.nextCoeff_prod _ _ (fun i _ => monic_X_sub_C _)]
    simp
  rw [nextCoeff_of_natDegree_pos (by rw [hP.natDegree_eq]; omega),hP.natDegree_eq] at nc
  simpa [coeff_sub,coeff_X_pow, show n-1 ≠ n by omega, show n ≠ n-1 by omega,
    ev,nc] using eq.symm


variable (D : Data K 9 10) (J : Arr K)

def sample (k : ℕ) (u v y : K) :=
  ∑ a, lagrangeWeight D.x a * D.x a^k * eval J u (D.x a) v y

def colSample (p : ℕ) (s v y : K) :=
  ∑ i, lagrangeWeight D.u i * D.u i^p * eval J (D.u i) s v y

lemma commute {A B C E G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype G]
    (f : A → B → C → E → G → K) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ g, f a b c e g) =
      ∑ b, ∑ c, ∑ e, ∑ g, ∑ a, f a b c e g := by
  rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun e _ => sum_comm

def wMoment {n : ℕ} (x : Fin n → K) (p : ℕ) :=
  ∑ a, lagrangeWeight x a * x a ^ p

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

lemma row_low (u v y : K) (k : ℕ) (hk : k+1 < 4) :
    (∑ a, lagrangeWeight D.x a * D.x a ^ k * eval J u (D.x a) v y) = 0 := by
  rw [row]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ =>
    sum_eq_zero fun h _ => ?_
  rw [wMoment,power_sum D.hx _ (by omega),if_neg (by omega),zero_mul]

lemma row_top (u v y : K) :
    (∑ a, lagrangeWeight D.x a * D.x a ^ 3 * eval J u (D.x a) v y) = rowStrip J 5 u v y := by
  rw [row,rowStrip]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun h _ => ?_
  rw [wMoment,power_sum D.hx _ (by omega)]
  split_ifs <;> first | omega | simp

lemma row_next (u v y : K) :
    (∑ a, lagrangeWeight D.x a * D.x a ^ 4 * eval J u (D.x a) v y) =
       rowStrip J 4 u v y + (∑ i, D.x i) * rowStrip J 5 u v y := by
  rw [row]
  simp only [rowStrip,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun h _ => ?_
  by_cases he : e.val = 5
  · rw [he,if_pos rfl,if_neg (by omega),zero_add,wMoment,moment_next D.hx (by omega)]
  rw [if_neg he,mul_zero,add_zero,wMoment,power_sum D.hx _ (by omega)]
  split_ifs <;> first | omega | simp


end
end Harborth.EvenStage.Ten.Square

