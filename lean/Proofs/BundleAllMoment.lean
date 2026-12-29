import BundleAllColumn
import BundleAllDerivative

/-! #129 §5.2. Form the weighted first-row moments before interpolation.
The multiplier (s+Y) shifts one of the two row powers by one. -/
namespace Harborth.EvenStage.BundleAll.Vertical
open Harborth.Paper1 Harborth.PoleCoefficients OrderOne.Shift Finset
open Harborth.EvenScalar.Grid.Vertical
noncomputable section
variable {K : Type} [Field K] {m n a d L k t : ℕ}
variable (D : Data K (2*a+1) (2*d)) (A : Array4 K m n)

def W (k : ℕ) (u y v : K) :=
  ∑ p, lagrangeWeight D.x p * D.x p ^ k * value A u (D.x p) v y

def Q (k : ℕ) (u y v : K) := W D A (k+1) u y v + W D A k u y v * y

def weight (e : ℕ) := ∑ p, lagrangeWeight D.x p * D.x p ^ e

lemma weight_zero {e : ℕ} (h : e < 2*a) : weight D e = 0 := by
  rw [weight,power_sum D.hx _ (by omega),if_neg (by omega)]

lemma row_sum (k b : ℕ) : (fun u y v => W D A k u y v * y^b) =
    ∑ i, ∑ j, ∑ e, ∑ h, (A i j e h * weight D (k+e.val)) •
      (fun u y v => u^i.val * y^(h.val+b) * v^j.val : Harborth.EvenScalar.Tri K) := by
  funext u y v
  simp only [W,value,OrderOne.Shift.val,Finset.sum_apply,weight,Pi.smul_apply,
    smul_eq_mul,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun h _ => sum_congr rfl fun p _ => by rw [pow_add,pow_add]; ring

lemma w_zero (cap : EndCols a d L A) (low : k+L ≤ a) : W D A k = 0 := by
  have e := row_sum D A k 0
  simp only [pow_zero,mul_one] at e
  refine e.trans ?_
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun f _ =>
    sum_eq_zero fun h _ => ?_
  by_cases z : A i j f h = 0
  · rw [z,zero_mul,zero_smul]
  have b := cap.1 f h i j z
  unfold caps at b
  rw [weight_zero D (by omega),mul_zero,zero_smul]

lemma q_box (cap : EndCols a d L A) (eq : k+t = a) :
    Q D A k ∈ StripBox K d a t := by
  have one (p b : ℕ) (le : p+b = k+1) :
      (fun u y v => W D A p u y v * y^b) ∈ StripBox K d a t := by
    rw [row_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun h _ => ?_
    by_cases z : A i j e h = 0
    · rw [z,zero_mul,zero_smul];exact Submodule.zero_mem _
    by_cases low : p+e.val < 2*a
    · rw [weight_zero D low,mul_zero,zero_smul];exact Submodule.zero_mem _
    have c := cap.1 e h i j z
    have g := cap.2 i j e h z
    unfold caps at c
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨_,_,_,by omega,by omega,by omega,rfl⟩
  have e := one (k+1) 0 rfl
  have f := one k 1 rfl
  simp only [pow_zero,mul_one,pow_one] at e f
  exact Submodule.add_mem _ e f

lemma column_zero [CharP K 2] (cap : EndCols a d L A) {p : ℕ} (hp : p+2 ≤ d)
    (s v y : K) :
    ∑ i, lagrangeWeight D.u i * D.u i ^ p * (D.u i+v) * value A (D.u i) s v y = 0 := by
  simp only [value,OrderOne.Shift.val,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun h _ => ?_
  by_cases z : A i j e h = 0
  · simp [z]
  have := (cap.2 i j e h z).1
  have q := difference_sum D.hu v p i.val (by omega)
  rw [if_neg (by omega)] at q
  simp only [CharTwo.sub_eq_add] at q
  rw [← mul_zero (A i j e h * v^j.val * s^e.val * y^h.val),← q,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

#print axioms column_zero
#print axioms q_box
end
end Harborth.EvenStage.BundleAll.Vertical
