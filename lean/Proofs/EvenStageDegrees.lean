import EvenStageTable

/-! Card 202, §4. Division by Y-s lowers the separate and total
row bounds. Each surviving monomial has two predecessor witnesses
on the same antidiagonal, in opposite directions. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Two Polynomial
noncomputable section
variable {K : Type} [Field K] {a d N : ℕ} {P Q : Table K d d}

def Caps (a i : ℕ) (P : Table K d d) :=
  ∀ f e g h, coeff P f e g h ≠ 0 →
  f.val+g.val+2 ≤ 2*d ∧ e+h+i+2 ≤ 2*a ∧ e+i ≤ a ∧ h+i ≤ a ∧
  f.val+h+i+3 ≤ a+d ∧ e+g.val+i+3 ≤ a+d ∧
  (f.val=d → e+i+2 ≤ a) ∧ (g.val=d → h+i+2 ≤ a)

lemma caps_zero (h : Translated a P) : Caps a 0 P := by
  intro f e g k ne
  have cap := h f e g k ne
  dsimp [colFirst,rowFirst,caps,translated] at cap
  omega

def DivStep (P Q : Table K d d) := ∀ i j, P i j = (X-C X)*Q i j

lemma DivStep.witness_s (eq : DivStep P Q) (f g : Fin (d+1)) (e h : ℕ)
    (ne : coeff Q f e g h ≠ 0) :
    ∃ E H, e+1 ≤ E ∧ E+H=e+h+1 ∧ coeff P f E g H ≠ 0 := by
  unfold DivStep at eq
  induction h generalizing e with
  | zero =>
    refine ⟨e+1,0,le_rfl,by omega,?_⟩
    simpa [coeff,eq,sub_mul,coeff_sub,coeff_C_mul] using ne
  | succ h ih =>
    by_cases z : coeff P f (e+1) g (h+1) = 0
    · have c : coeff Q f (e+1) g h = coeff Q f e g (h+1) := by
        unfold coeff at *
        rw [eq,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_sub,coeff_X_mul] at z
        exact sub_eq_zero.mp z
      obtain ⟨E,H,le,s,t⟩ := ih (e+1) (by rwa [c])
      exact ⟨E,H,by omega,by omega,t⟩
    exact ⟨e+1,h+1,le_rfl,by omega,z⟩

lemma DivStep.witness_y (eq : DivStep P Q) (f g : Fin (d+1)) (e h : ℕ)
    (ne : coeff Q f e g h ≠ 0) :
    ∃ E H, h+1 ≤ H ∧ E+H=e+h+1 ∧ coeff P f E g H ≠ 0 := by
  unfold DivStep at eq
  induction e generalizing h with
  | zero =>
    refine ⟨0,h+1,le_rfl,by omega,?_⟩
    simpa [coeff,eq,sub_mul,coeff_sub,coeff_C_mul] using ne
  | succ e ih =>
    by_cases z : coeff P f (e+1) g (h+1) = 0
    · have c : coeff Q f (e+1) g h = coeff Q f e g (h+1) := by
        unfold coeff at *
        rw [eq,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_sub,coeff_X_mul] at z
        exact sub_eq_zero.mp z
      obtain ⟨E,H,le,s,t⟩ := ih (h+1) (by rwa [← c])
      exact ⟨E,H,by omega,by omega,t⟩
    exact ⟨e+1,h+1,le_rfl,by omega,z⟩

theorem DivStep.bounds (eq : DivStep P Q) (h : Caps a N P) : Caps a (N+1) Q := by
  intro f e g k ne
  obtain ⟨E,H,s,t,z⟩ := eq.witness_s f g e k ne
  obtain ⟨U,V,u,v,w⟩ := eq.witness_y f g e k ne
  have h1 := h _ _ _ _ z
  have h2 := h _ _ _ _ w
  omega

def CoeffSym (P : Table K d d) := ∀ f e g h, coeff P f e g h = coeff P g h f e

theorem DivStep.symmetry [CharP K 2] (eq : DivStep P Q) (sym : CoeffSym P) : CoeffSym Q := by
  intro f e g h
  unfold DivStep at eq
  induction h generalizing e with
  | zero =>
    have z := sym f (e+1) g 0
    simpa [coeff,eq,sub_mul,coeff_sub,coeff_C_mul,CharTwo.neg_eq] using z
  | succ h ih =>
    have z := sym f (e+1) g (h+1)
    simp only [coeff,eq,add_mul,coeff_add,coeff_X_mul,coeff_C_mul,sub_eq_add_neg,
      CharTwo.neg_eq] at z
    specialize ih (e+1)
    unfold coeff at ih ⊢
    rw [ih,add_comm] at z
    exact add_right_cancel z

lemma DivStep.eval [CharP K 2] (eq : DivStep P Q) (u s v y : K) :
    W P u s v y = (s+y)*W Q u s v y := by
  unfold DivStep at eq
  simp only [W,Harborth.Paper1.evalBiv,eq,eval_mul,Polynomial.eval_add,eval_X,eval_C,
    sub_eq_add_neg,CharTwo.neg_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

#print axioms DivStep.bounds
#print axioms DivStep.symmetry
end
end Harborth.EvenStage.OrderOne

