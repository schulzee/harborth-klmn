import EvenStageBracket

/-! Card 202, §4. Multiplying (11) by the following strip gives the
two zero brackets. This includes the highest column exponent d. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Polynomial
noncomputable section
variable {K : Type} [Field K] {a d N : ℕ} {x : Fin (2*a) → K} {u : Fin (2*d) → K}

lemma rebuild (P : Mask K a d) (A : Strip K a d) (bit : ∀ b c i, P b c i ^ 2 = P b c i)
    (h : ℕ) :
    bracket x u (timesRow x (masked x u P A) h) =
      ∑ q, ∑ e, ∑ l, A q e l * probe x u (timesGap x (masked x u P A)) (q.val+1)
        e.val (l.val+2*h) := by
  simp only [bracket,probe,Finset.mul_sum]
  rw [commute (g:=fun q e l b c i => A q e l *
    (powerWeight x b c e.val (l.val+2*h) * (lagWt u i * u i^(q.val+1) *
      timesGap x (masked x u P A) b c i)))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i _ => ?_
  have eq : timesRow x (masked x u P A) h b c i ^ 2 =
      masked x u P A b c i * (x c ^ h)^2 * stripValue A (x b) (u i) (x c) := by
    unfold timesRow masked
    rw [mul_pow,mul_pow,bit]; ring
  rw [eq,← mul_assoc]
  conv => lhs; arg 2; unfold stripValue
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun l _ => by unfold powerWeight factor timesGap; ring

lemma strip_step [Infinite K] {A B : Strip K a d} {W U : Func K}
    (a0 : Bounds N A W) (a1 : Bounds (N+1) B U)
    (step : ∀ z s v y, W z s v y = (s+y)*U z s v y)
    (P : Mask K a d) :
    masked x u P A = timesGap x (masked x u P B) := by
  funext b c i
  obtain ⟨f,_,top,ef⟩ := a0.col (x b) (u i) (x c)
  obtain ⟨g,_,top',eg⟩ := a1.col (x b) (u i) (x c)
  have eq : f = C (x b+x c) * g := by
    apply Polynomial.funext
    intro z; rw [eval_mul,eval_C,ef,eg,step]
  unfold timesGap masked
  rw [← top,← top',eq,coeff_C_mul]; ring

theorem extended_eleven [CharP K 2] [Infinite K]
    (hx : Function.Injective x) (hu : Function.Injective u)
    (axes : ∀ k l p q, Axis x u k l × Axis u x p q)
    {A B : Strip K a d} {W U : Func K} (a0 : Bounds N A W) (a1 : Bounds (N+1) B U)
    (step : ∀ z s v y, W z s v y = (s+y)*U z s v y)
    (P : Mask K a d) (bit : ∀ b c i, P b c i ^ 2 = P b c i)
    (hz : horizontalSq x u (masked x u P A) = 0)
    (q k l : ℕ) (hq : q ≤ d) (hk : k < a) (hl : l ≤ a) :
    probe x u (masked x u P A) q k l = 0 := by
  have base (i e t : ℕ) (hi : i < d) (he : e < a) (ht : t ≤ a) :
      probe x u (masked x u P A) i e t = 0 := by
    obtain ⟨C,D⟩ := axes t e d i
    exact equation_eleven hx hu C D _ hz hi he ht
  rcases hq.eq_or_lt with h|h
  · subst q
    rw [strip_step a0 a1 step]
    apply extend_probe hx hu axes _ _ hk hl
    intro j hj
    rw [rebuild P B bit]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun e _ =>
      Finset.sum_eq_zero fun t _ => ?_
    by_cases z : B i e t = 0
    · rw [z,zero_mul]
    obtain ⟨hi,he,ht⟩ := a1.support i e t z
    rw [← strip_step a0 a1 step,base _ _ _ (by omega) (by omega) (by omega),mul_zero]
  exact base q k l h hk hl

lemma top_probe {x : Fin (2*a) → K} (hx : Function.Injective x)
    {u : Fin (2*d) → K} (hu : Function.Injective u) (hd : 2 ≤ d)
    (P : Mask K a d) (V : Vertical K a d) {A : Strip K a d} {W : Func K}
    (B : Bounds N A W) (t k l : ℕ) (hk : k+2 ≤ a+N) :
    tests x u P V W (d-1) t k l = probe x u (masked x u P A) t k l := by
  rw [first_sum hx P V u B _ _ _ _ hk]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨f,hf,lead,h⟩ := B.col (x b) (u j) (x c)
  have deg : (f * X^(d-1)).natDegree ≤ 2*d-1 :=
    natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  have e := coeff_top_eq_sum_lagrange hu (by omega) deg
  rw [show 2*d-1=d+(d-1) by omega,coeff_mul_X_pow,lead] at e
  have z : (∑ i, lagWt u i * u i ^ (d-1) * W (u i) (x b) (u j) (x c)) =
      stripValue A (x b) (u j) (x c) := by
    rw [e]
    simp only [eval_mul,eval_pow,eval_X,h,lagWt_eq_lagrangeWeight]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [z]
  unfold masked
  ring


#print axioms extended_eleven
end
end Harborth.EvenStage.OrderOne
