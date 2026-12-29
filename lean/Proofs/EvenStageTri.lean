import EvenStageDetector
import EvenStagePlain

/-! Card 202, Lemma 5(c). A total-degree triangular coefficient array.
Complementation turns ordered moments into full Lagrange sums. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {n : ℕ}
abbrev Tri (K : Type) (n : ℕ) := Fin n → Fin n → K
namespace Tri
def value (f : Tri K n) (u v : K) := ∑ i, ∑ j, f i j * u ^ i.val * v ^ j.val

def Sym (f : Tri K n) := ∀ i j, f i j = f j i
def Bound (f : Tri K n) := ∀ i j, f i j ≠ 0 → i.val + j.val + 2 ≤ n

lemma swap {f : Tri K n} (hf : Sym f) (u v : K) : value f u v = value f v u := by
  unfold value
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hf j i]; ring

lemma interchange {r : ℕ} (g : Fin n → Fin n → Fin r → Fin r → K) :
    (∑ i, ∑ j, ∑ p, ∑ q, g i j p q) = ∑ p, ∑ q, ∑ i, ∑ j, g i j p q := by
  have e (i : Fin n) : (∑ j, ∑ p, ∑ q, g i j p q) =
      ∑ p, ∑ q, ∑ j, g i j p q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  simp_rw [e]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

lemma total_moment {u : Fin n → K} (hu : Function.Injective u)
    {f : Tri K n} (hb : Bound f) (p q : ℕ) (cap : p+q < n) :
    (∑ i, ∑ j, lagWt u i * lagWt u j * value f (u i) (u j) * (u i ^ p * u j ^ q)) = 0 := by
  simp only [value,Finset.sum_mul,Finset.mul_sum]
  rw [interchange]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases h : f r t = 0
  · simp [h]
  have bound := hb r t h
  trans f r t * plain u 0 (mono (r.val+p) 0 (t.val+q) 0)
  · simp only [plain,LinearMap.coe_mk,AddHom.coe_mk,mono,pow_add,pow_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [plain_mono u hu _ (by omega),mul_zero]

variable [CharP K 2]
lemma total_square {u : Fin n → K} (hu : Function.Injective u)
    {f : Tri K n} (hb : Bound f) :
    (∑ i, ∑ j, lagWt u i * lagWt u j * u i * value f (u i) (u j) ^ 2) = 0 := by
  simp only [value,CharTwo.sum_sq,Finset.mul_sum]
  rw [interchange]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases h : f r t = 0
  · simp [h]
  have bound := hb r t h
  trans (f r t)^2 * plain u 0 (mono (r.val*2+1) 0 (t.val*2) 0)
  · simp only [plain,LinearMap.coe_mk,AddHom.coe_mk,mono,pow_add,pow_zero,pow_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [plain_mono u hu _ (by omega),mul_zero]

lemma responses {u : Fin n → K} (hu : Function.Injective u)
    {f : Tri K n} (hf : Sym f) (hb : Bound f) (T : Tournament (Fin n))
    {p q : ℕ} (cap : p+q+2 ≤ n) :
    response T u (value f) p q = response T u (value f) q p := by
  let W (i j) := lagWt u i * lagWt u j * (u i - u j) * value f (u i) (u j) *
    (u i^p * u j^q)
  apply sub_eq_zero.mp
  rw [char2_sub_eq_add]
  trans ∑ i, ∑ j, W i j
  · rw [← Balanced.split T W (by simp [W])]
    simp only [response,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold W
    rw [swap hf (u j) (u i),char2_sub_eq_add,char2_sub_eq_add]; ring
  trans (∑ i, ∑ j, lagWt u i * lagWt u j * value f (u i) (u j) * (u i ^ (p+1) * u j ^ q)) -
    ∑ i, ∑ j, lagWt u i * lagWt u j * value f (u i) (u j) * (u i ^ p * u j ^ (q+1))
  · simp only [← Finset.sum_sub_distrib,W,pow_succ]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [total_moment hu hb _ _ (by omega),total_moment hu hb _ _ (by omega),sub_zero]

#print axioms responses
end Tri
end
end Harborth.EvenStage

