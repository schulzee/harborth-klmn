import TwoEven47Values
namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Matrix
noncomputable section
variable {a d j : ℕ} {f : Coef a d j} {G : B1 a d}

def supported (G : B1 a d) (j : ℕ) : Submodule (K a d) (Coef a d j) where
  carrier := { f | ∀ p q r, r ≠ .inl p → r ≠ .inr q → G.R (.inl (p,q)) (.inr r) = 1 →
    value f p q (lam r) = 0 }
  zero_mem' := by intros p q r _ _ _; simp [value]
  add_mem' := by
    intro f g hf hg p q r e d z
    have h₁ := hf p q r e d z
    have h₂ := hg p q r e d z
    simpa only [value,Pi.add_apply,add_mul,sum_add_distrib,add_zero] using congrArg₂ (· + ·) h₁ h₂
  smul_mem' := by
    intro c f hf p q r e d z
    have h₁ := hf p q r e d z
    simpa only [value,Pi.smul_apply,smul_eq_mul,mul_sum,← mul_assoc,mul_zero] using
      congrArg (c * ·) h₁

theorem off (h : f ∈ supported G j) (p : A a) (q : A d) (r : T a d)
    (e : r ≠ .inl p) (g : r ≠ .inr q) : term G f p q r = 0 := by
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) (G.R (.inl (p,q)) (.inr r)) with hz|hz
  · simp [term,hz]
  simp [term,h p q r e g hz]

theorem includeA (h : f ∈ supported G j) (ha : f ∈ LinearMap.ker (zeroA a d j).mulVecLin) :
    f ∈ spaceA G j := by
  refine ⟨ha,fun z => ∑ p, term G f p z.2 (.inr z.2) * s p ^ z.1.val,?_⟩
  funext i
  rw [eval_moments]
  have reduce (p : A a) (q : A d) (r : T a d) (e : r ≠ .inr q) :
      term G f p q r = 0 := by
    by_cases g : r = .inl p
    · simp [term,g,vanA ha p q]
    exact off h p q r g e
  simp only [mulVecLin_apply,mulVec,dotProduct,rhsA,of_apply,Fintype.sum_prod_type,
    ite_mul,zero_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [sum_ite_eq,mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single (.inr q)]
  · ring
  · intros r _ e; simp [reduce p q r e]
  · simp
theorem includeB (h : f ∈ supported G j) (hb : f ∈ LinearMap.ker (zeroB a d j).mulVecLin) :
    f ∈ spaceB G j := by
  refine ⟨hb,fun z => ∑ q, term G f z.2 q (.inl z.2) * u q ^ z.1.val,?_⟩
  funext i
  rw [eval_moments]
  have reduce (p : A a) (q : A d) (r : T a d) (e : r ≠ .inl p) :
      term G f p q r = 0 := by
    by_cases g : r = .inr q
    · simp [term,g,vanB hb p q]
    exact off h p q r e g
  simp only [mulVecLin_apply,mulVec,dotProduct,rhsB,of_apply,Fintype.sum_prod_type,
    ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [sum_ite_eq,mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [sum_eq_single (.inl p)]
  · ring
  · intros r _ e; simp [reduce p q r e]
  · simp

#print axioms includeA
#print axioms includeB
end
end Harborth.TwoEven47
