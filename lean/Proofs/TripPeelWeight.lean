import TripPeel
import Bridge26Peel
namespace Harborth.TripArc.Peel
open Harborth.MainConjecture Harborth.Upper Cut Finset
open scoped Classical
noncomputable section
variable {l m n a b : ℕ} (D : Drawing l m n) (t : ℝ)

def leaf (l m : ℕ) (t : ℝ) (i : Fin (l+m)) :=
  Sum.elim (fun _ => (1:ℝ)) (fun _ => t) (finSumFinEquiv.symm i)

def pairCost (u v : Fin n) :=
  (∑ i, ∑ j, leaf l m t i * leaf l m t j * (score D (star u i) (star v j) : ℝ)) / t

def touchA (v : Fin n) := ∑ j : Fin m, cross D (A v) (fun i => core i j)
def touchB (v : Fin n) := ∑ i : Fin l, cross D (B v) (fun j => core i j)
def touch (v : Fin n) := (touchA D v : ℝ) / t + touchB D v

def total :=
  (Bip.count (ab.draw D) : ℝ) / t + (∑ v, touch D t v) + (∑ v, ∑ w, pairCost D t v w)/2

def Q (a b c : ℕ) (D : Drawing (2*a) (2*b) (2*c)) (t : ℝ) :=
  total D t - Bridge26.baseline a b c t

theorem pair_symm (u v : Fin n) : pairCost D t u v = pairCost D t v u := by
  unfold pairCost
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (leaf _ _ _ _),score_symm]

theorem pair_nonneg (ht : 0 < t) (u v : Fin n) : 0 ≤ pairCost D t u v := by
  have h (i : Fin (l+m)) : 0 ≤ leaf l m t i := by
    unfold leaf
    cases finSumFinEquiv.symm i <;> simp [ht.le]
  unfold pairCost
  exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (h i) (h j)) (by positivity)) ht.le

theorem core_cost (P : Drawing (2*a) (2*b) n) (u v : Fin n) (ne : u ≠ v)
    (h : cross P (star u) (star v) = 0) (ht : 0 < t) :
    2*(a:ℝ)*b*(b-1:ℝ)+2*b*a*(a-1:ℝ)/t ≤ touch P t u + touch P t v := by
  have A := sum_le_sum (s:=univ) (fun j _ => coreA P u v ne h j)
  have B := sum_le_sum (s:=univ) (fun i _ => coreB P u v ne h i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,z_even] at A B
  have lo (d : ℕ) : (d:ℝ)*(d-1 : ℝ) = ↑(d*(d-1)) := by
    cases d <;> simp
  have x : 2*(b:ℝ)*a*(a-1:ℝ) ≤ (touchA P u:ℝ)+touchA P v := by
    rw [mul_assoc (2*(b:ℝ)),lo]
    exact_mod_cast A
  have y : 2*(a:ℝ)*b*(b-1:ℝ) ≤ (touchB P u:ℝ)+touchB P v := by
    rw [mul_assoc (2*(a:ℝ)),lo]
    exact_mod_cast B
  unfold touch
  have d := div_le_div_of_nonneg_right x ht.le
  rw [add_div] at d
  linarith only [y,d]

#print axioms core_cost
end
end Harborth.TripArc.Peel
