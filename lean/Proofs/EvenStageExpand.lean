import EvenStageDegrees

namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Two Polynomial
noncomputable section
variable {K : Type} [Field K] {a d N : ℕ} {P : Table K d d}

def arr (a : ℕ) (P : Table K d d) : Half K a d :=
  fun m => coeff P m.1.1 m.1.2 m.2.1 m.2.2

lemma Caps.good (cap : Caps a N P) : supported (arr a P) := by
  intro m ne
  have c := cap _ _ _ _ ne
  unfold OrderOne.good; omega

lemma fin_expand {R : Type} [CommRing R] {a : ℕ} (p : R[X])
    (z : ∀ m, p.coeff m ≠ 0 → m ≤ a) :
    p = ∑ i : Fin (a+1), C (p.coeff i.val)*X^i.val := by
  have deg : p.natDegree < a+1 := by
    by_cases h : p = 0
    · simp [h]
    exact Nat.lt_succ_of_le (z _ (leadingCoeff_ne_zero.mpr h))
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i)*X^i)]
  exact p.as_sum_range_C_mul_X_pow' deg

lemma Caps.expand (cap : Caps a N P) (f g : Fin (d+1)) :
    P f g = ∑ h : Fin (a+1), ∑ e : Fin (a+1),
      C (C (coeff P f e g h) * X^e.val) * X^h.val := by
  have outer : ∀ h, (P f g).coeff h ≠ 0 → h ≤ a := by
    intro h ne
    by_contra z
    apply ne
    ext e
    rw [coeff_zero]
    by_contra n
    have c := cap f e g h n
    omega
  conv => lhs; rw [fin_expand _ outer]
  refine Finset.sum_congr rfl fun h _ => ?_
  have inner : ∀ e, ((P f g).coeff h.val).coeff e ≠ 0 → e ≤ a := by
    intro e ne
    have c := cap f e g h ne
    omega
  rw [fin_expand _ inner,map_sum,Finset.sum_mul]
  rfl

lemma Caps.diag_degree (cap : Caps a N P) (ha : 2 ≤ a) (f g : Fin (d+1)) :
    ((P f g).eval X).natDegree < 2*a := by
  rw [cap.expand]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  refine lt_of_le_of_lt ?_ (show 2*a-1 < 2*a by omega)
  apply natDegree_sum_le_of_forall_le
  intro h _
  apply natDegree_sum_le_of_forall_le
  intro e _
  by_cases z : coeff P f e g h = 0
  · simp [z]
  have c := cap f e g h z
  rw [mul_assoc,← pow_add]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))

lemma Caps.at_pair (cap : Caps a N P) (f g : Fin (d+1)) (s y : K) :
    ((P f g).eval (C y)).eval s =
      ∑ e : Fin (a+1), ∑ h : Fin (a+1), coeff P f e g h * s^e.val * y^h.val := by
  rw [cap.expand,Finset.sum_comm (f:=fun (e h : Fin (a+1)) => coeff P f e g h * s^e.val * y^h.val)]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

lemma Caps.expansion (cap : Caps a N P) (u s v y : K) :
    W P u s v y = ∑ m, arr a P m * basis m u s v y := by
  simp only [W,evalBiv,cap.at_pair,Finset.sum_mul,Fintype.sum_prod_type,arr,basis,mono]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun h _ => by ring

#print axioms Caps.expansion
#print axioms Caps.diag_degree
end
end Harborth.EvenStage.OrderOne

