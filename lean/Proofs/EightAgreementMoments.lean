import EightAgreementDefs
import EightAgreementMap
import PoleCoefficientsMoments
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

abbrev Row (m : ℕ) := Fin (2*m+1)
def coeff (P : Poly K m) : Fin (m-2) → Fin 2 → K := fun i x => P x i

def atY {X : Type} (P : Fin n → X → K) (y : K) := ∑ i, y^i.val • P i

lemma value_coeff (P : Poly K m) (u y : K) :
    value P u y = atY (coeff P) y 0 + u * atY (coeff P) y 1 := by
  unfold value
  rw [Fin.sum_univ_two]
  simp only [atY,coeff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
    Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

lemma coeff_ne {P : Poly K m} (ne : P ≠ 0) : coeff P ≠ 0 := by
  intro z
  exact ne (funext fun x => funext fun i => congrFun (congrFun z i) x)

variable (D : Data K (2*m+1) 8) (M : Row m → Mask) (P : Poly K m)

lemma ac_moment (em : emom D M P) (t : Fin 6) (l : ℕ) (hl : l ≤ m+2) :
    ∑ a, lagrangeWeight D.x a * D.x a ^ l *
      A D.u (M a) (atY (coeff P) (D.x a)) t = 0 := by
  refine Eq.trans ?_ (em t.val l (by omega) hl)
  simp only [A_apply,raw,V,value_coeff,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  cases M a i j <;> simp
  ring

lemma across (hm : 4 ≤ m) (em : emom D M P) :
    ∃ L : Fin (m-2) → Fin 6 → K, ∀ a,
      A D.u (M a) (atY (coeff P) (D.x a)) = atY L (D.x a) := by
  choose U deg val using fun t => PoleCoefficients.interpolate_null D.hx
    (b:=m-3) (by omega) (fun a => A D.u (M a) (atY (coeff P) (D.x a)) t)
    (fun l hl => ac_moment D M P em t l (by omega))
  refine ⟨fun i t => (U t).coeff i.val,?_⟩
  intro a
  funext t
  rw [← val]
  have e := (U t).as_sum_range_C_mul_X_pow' (show (U t).natDegree < m-2 by
    have := deg t; omega)
  conv_lhs => rw [e]
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,atY,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => by ring

lemma A_mem {u : Ix → K} (F : Subfield K) (hu : ∀ i, u i ∈ F)
    (M : Mask) (Q : Fin 2 → K) (hq : ∀ i, Q i ∈ F) (t : Fin 6) : A u M Q t ∈ F := by
  have lw (j) : lagrangeWeight u j ∈ F := by
    rw [lagrangeWeight]
    exact F.inv_mem (F.prod_mem fun i _ => F.sub_mem (hu _) (hu _))
  rw [A_apply]
  apply F.sum_mem
  intro j _
  refine F.mul_mem (F.mul_mem (lw j) (F.pow_mem (hu _) _)) ?_
  unfold raw
  exact F.sum_mem fun i _ => F.mul_mem (F.mul_mem (F.mul_mem
    (F.mul_mem (lw i) (F.pow_mem (hu i) _)) (F.add_mem (hu _) (hu _)))
    (F.add_mem (hq 0) (F.mul_mem (hu i) (hq 1)))) (by cases M i j <;> simp)
end
end Harborth.EvenStage.Eight
