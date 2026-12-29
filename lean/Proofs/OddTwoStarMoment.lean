import OddTwoStarDefs
import PoleCoefficientsMoments
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
namespace Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
set_option maxHeartbeats 1600000
open Polynomial in
lemma next_power {u : Fin (2*d) → K} (hu : Function.Injective u) (hd : 3 ≤ d) :
    (∑ i, lagrangeWeight u i * u i^(2*d)) = ∑ i, u i := by
  let P : K[X] := ∏ i, (Polynomial.X - C (u i))
  have hP : P.IsMonicOfDegree (2*d) :=
    ⟨by simp [P],monic_prod_X_sub_C u Finset.univ⟩
  have hX : (Polynomial.X^(2*d) : K[X]).IsMonicOfDegree (2*d) := ⟨by simp,monic_X_pow _⟩
  have ht := IsMonicOfDegree.natDegree_sub_lt (by omega) hX hP
  have eq := coeff_top_eq_sum_lagrange hu (by omega) (P := Polynomial.X^(2*d)-P) (by omega)
  have ev (i) : P.eval (u i) = 0 := by
    simp only [P,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have nc : P.nextCoeff = -(∑ i, u i) := by
    unfold P
    rw [Monic.nextCoeff_prod _ _ (fun i _ => monic_X_sub_C _)]
    simp
  rw [nextCoeff_of_natDegree_pos (by rw [hP.natDegree_eq]; omega),hP.natDegree_eq] at nc
  simpa [coeff_sub,coeff_X_pow, show 2*d-1 ≠ 2*d by omega, show 2*d ≠ 2*d-1 by omega,
    ev,nc] using eq.symm


def cx (D : Data K (2*a+1) (2*d)) (J : Arr K a d) (p : ℕ) (s v y : K) :=
  ∑ i, lagrangeWeight D.u i * D.u i^p * (D.u i+v) * eval J (D.u i) s v y

def rx (D : Data K (2*a+1) (2*d)) (J : Arr K a d) (k : ℕ) (u v y : K) :=
  ∑ r, lagrangeWeight D.x r * D.x r^k * (D.x r+y) * eval J u (D.x r) v y

variable (D : Data K (2*a+1) (2*d)) (J : Arr K a d)

lemma cx_sum (p : ℕ) (s v y : K) :
    cx D J p s v y = ∑ i : Fin (d+2),
      (∑ k, lagrangeWeight D.u k * D.u k^p * (D.u k+v) * D.u k^i.val) * col J i s v y := by
  simp only [cx,eval,OrderOne.Shift.val,col,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by ring

variable [CharP K 2]

lemma rx_small (ha : 3 ≤ a) (k : ℕ) (hk : k+2 ≤ a) (u v y : K) :
    rx D J k u v y = if k+2=a then row J u v y else 0 := by
  rw [show (if k+2=a then row J u v y else 0) = (if k+2=a then (1:K) else 0)*row J u v y
    by split <;> simp]
  simp only [rx,eval,OrderOne.Shift.val,row,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have ex (e : Fin (a+2)) :
      (∑ r, ∑ l, lagrangeWeight D.x r * D.x r^k * (D.x r+y) *
        (J i j e l * u^i.val * v^j.val * D.x r^e.val * y^l.val)) =
      (if k+e.val+2=2*a+1 then (1:K) else 0) *
        ∑ l, J i j e l * u^i.val * v^j.val * y^l.val := by
    rw [← difference_sum D.hx y k e.val (by omega),sum_mul]
    simp only [CharTwo.sub_eq_add,mul_sum]
    exact sum_congr rfl fun r _ => sum_congr rfl fun l _ => by ring
  simp_rw [ex]
  rw [sum_eq_single_of_mem (Fin.last (a+1)) (mem_univ _)]
  · simp [show k+(a+1)+2=2*a+1 ↔ k+2=a by omega,mul_sum]
  · intro e _ he
    have ne : e.val ≠ a+1 := fun eq => he (Fin.ext eq)
    rw [if_neg (by omega),zero_mul]

lemma cx_small (hd : 3 ≤ d) (p : ℕ) (hp : p+3 ≤ d) (s v y : K) :
    cx D J p s v y = if p+3=d then top J s v y else 0 := by
  rw [cx_sum,sum_eq_single_of_mem (Fin.last (d+1)) (mem_univ _)]
  · simp only [← CharTwo.sub_eq_add,difference_sum D.hu v p (d+1) (by omega),
      Fin.val_last,top]
    split_ifs <;> first | omega | simp
  · intro e _ he
    have ne : e.val ≠ d+1 := fun eq => he (Fin.ext eq)
    simp only [← CharTwo.sub_eq_add,difference_sum D.hu v p e.val (by omega)]
    rw [if_neg (by omega),zero_mul]


lemma cx_high (hd : 3 ≤ d) (s v y : K) :
    cx D J (d-2) s v y = mid J s v y + (v + ∑ i, D.u i)*top J s v y := by
  let t : Fin (d+2) := ⟨d,by omega⟩
  let w := Fin.last (d+1)
  have ne : t ≠ w := by simp [t,w,Fin.ext_iff]
  rw [cx_sum,← sum_subset (subset_univ ({t,w} : Finset (Fin (d+2))))]
  · rw [sum_pair ne]
    have lo : (∑ k, lagrangeWeight D.u k * D.u k^(d-2) * (D.u k+v) * D.u k^t.val) = 1 := by
      simp only [← CharTwo.sub_eq_add,difference_sum D.hu v (d-2) t.val (by simp [t]; omega)]
      rw [if_pos (by simp [t]; omega)]
    have hi : (∑ k, lagrangeWeight D.u k * D.u k^(d-2) * (D.u k+v) * D.u k^w.val) =
        v + ∑ i, D.u i := by
      rw [← next_power D.hu hd]
      have e : (∑ k, lagrangeWeight D.u k * D.u k^(d-2+w.val)) = 1 := by
        rw [power_sum D.hu _ (by simp [w];omega),if_pos (by simp [w];omega)]
      conv_rhs => lhs; rw [← mul_one v,← e]
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [show D.u i^(2*d) = D.u i^(d-2+w.val+1) by congr 1; simp [w]; omega,
        pow_succ,pow_add]
      ring
    rw [lo,hi,one_mul]; rfl
  · intro e _ he
    simp only [mem_insert,mem_singleton,Fin.ext_iff,t,w,Fin.val_last] at he
    simp only [← CharTwo.sub_eq_add,difference_sum D.hu v (d-2) e.val (by omega)]
    rw [if_neg (by omega),zero_mul]

#print axioms cx_high
#print axioms rx_small
end
end Harborth.EvenStage.OddTwo.Star
