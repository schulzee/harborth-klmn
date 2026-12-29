import ThreeOdd47MixedValues

namespace Harborth.ThreeOdd47.Mixed
open Finset Matrix
noncomputable section
variable {a h n j : ℕ} {Z : Type} [Field Z] (φ : K a h →+* Z)
variable (B : B1 a h n) (b c : Fin n)

def localA (j : ℕ) (v : Fin n) := supported φ B v (a+1-j) (h-j) ⊓ rowsA φ j
def localB (j : ℕ) (v : Fin n) := supported φ B v (a-j) (h+1-j) ⊓ rowsB φ j

theorem includeA (hj : j ≤ min a h) : localA φ B j c ≤ upA B b φ j := by
  intro f hf
  refine ⟨hf.2,fun z => ∑ p, term φ B c f p z.1 (.inr z.1) * φ (x p) ^ z.2.val,?_⟩
  funext i
  rw [hub_test B c b (a+1-j) (h-j) (a+j) (h+1+j) (by omega) (by omega),eval_moments]
  have reduce (p : O a) (q : O h) (r : T a h) (e : r ≠ .inr q) :
      term φ B c f p q r = 0 := by
    by_cases g : r = .inl p
    · simp [term,g,vanA φ hf.2 p q]
    exact off φ B c hf.1 p q r g e
  simp only [mulVecLin_apply,mulVec,dotProduct,zeroB,transpose_apply,of_apply,Matrix.map_apply,
    apply_ite φ,map_zero,map_mul,map_pow,Fintype.sum_prod_type,ite_mul,zero_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_ite_eq' _ i.1]
  simp only [mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single (.inr q)]
  · ring
  · intros r _ e; simp [reduce p q r e]
  · simp

theorem includeB (hj : j ≤ min a h) : localB φ B j c ≤ upB B b φ j := by
  intro f hf
  refine ⟨hf.2,fun z => ∑ q, term φ B c f z.1 q (.inl z.1) * φ (y q) ^ z.2.val,?_⟩
  funext i
  rw [hub_test B c b (a-j) (h+1-j) (a+1+j) (h+j) (by omega) (by omega),eval_moments]
  have reduce (p : O a) (q : O h) (r : T a h) (e : r ≠ .inl p) :
      term φ B c f p q r = 0 := by
    by_cases g : r = .inr q
    · simp [term,g,vanB φ hf.2 p q]
    exact off φ B c hf.1 p q r e g
  simp only [mulVecLin_apply,mulVec,dotProduct,zeroA,transpose_apply,of_apply,Matrix.map_apply,
    apply_ite φ,map_zero,map_mul,map_pow,Fintype.sum_prod_type,ite_mul,zero_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_ite_eq' _ i.2.1]
  simp only [mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [sum_eq_single (.inl p)]
  · ring
  · intros r _ e; simp [reduce p q r e]
  · simp

#print axioms includeA
#print axioms includeB
end
end Harborth.ThreeOdd47.Mixed
