import EvenStageAlt

/-! Card 202, Theorem A after the column-first translation.
No stage, determinant, derivative, or successor hypothesis remains.
Only the crossing and key equations on T₁ are used. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Tri Polynomial
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a d N : ℕ}

theorem forms_of_chain (ha : 2 ≤ a) (hd : 2 ≤ d)
    (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))
    (axes : ∀ k l p q, Axis D.x D.u k l × Axis D.u D.x p q)
    (ind : Independent D.u) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (J : ℕ → Table K d d) (start : TranslatedMember D b c (J 0))
    (ne : ∀ i ≤ N, J i ≠ 0) (step : ∀ i < N, DivStep (J i) (J (i+1))) :
    Forms N (W ∘ J) (topArray a ∘ J) ∧ Caps a N (J N) := by
  have caps (i) (hi : i ≤ N) : Caps a i (J i) := by
    induction i with
    | zero => exact caps_zero start.1
    | succ i ih => exact (step i hi).bounds (ih (by omega))
  have of_alt (j : ℕ) (hj : j ≤ N) (alt : ∀ i ≤ j, Alt (J i)) :
      Forms j (W ∘ J) (topArray a ∘ J) := by
    refine ⟨fun i hi => (step i (by omega)).eval,
      fun i hi => (caps i (by omega)).toBounds hd (ne i (by omega)),?_⟩
    intro i hi
    exact ⟨_,(caps i (by omega)).rep (alt i hi)⟩
  have alt (j : ℕ) : j ≤ N → Alt (J j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      cases j with
      | zero => exact start.2.1
      | succ i =>
        have old (k : ℕ) (hk : k ≤ i) := ih k (by omega) (by omega)
        exact successor_alt D b c ha hd axes ind ho adj (of_alt i (by omega) old)
          start.2.2.1 start.2.2.2 rfl (caps _ hj)
          ((step i hj).symmetry (old i le_rfl).1) (step i hj)
  exact ⟨of_alt N le_rfl alt,caps _ le_rfl⟩

theorem exact_input (ha : 2 ≤ a) (hd : 2 ≤ d)
    (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))
    (axes : ∀ k l p q, Axis D.x D.u k l × Axis D.u D.x p q)
    (ind : Independent D.u) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J Q : Table K d d} (h : TranslatedMember D b c J)
    (eq : ∀ f g, J f g = (X-C X)^N * Q f g) (nz : Q ≠ 0) :
    Input N (D.tournaments adj) D.x D.u Q := by
  let P (i : ℕ) : Table K d d := fun f g => (X-C X)^(N-i) * Q f g
  have first : P 0 = J := by funext f g; simp [P,eq]
  have last : P N = Q := by funext f g; simp [P]
  have ne (i : ℕ) (_ : i ≤ N) : P i ≠ 0 := by
    intro z
    apply nz
    funext f g
    exact (mul_eq_zero.mp (congrFun (congrFun z f) g)).resolve_left
      (pow_ne_zero _ (X_sub_C_ne_zero _))
  have step (i : ℕ) (hi : i < N) : DivStep (P i) (P (i+1)) := by
    intro f g
    unfold P
    rw [show N-i=N-(i+1)+1 by omega,pow_succ',mul_assoc]
  obtain ⟨forms,cap⟩ := forms_of_chain ha hd D b c axes ind ho adj P (by rwa [first]) ne step
  rw [last] at cap
  apply input_of_forms ha hd D b c axes ho adj forms _ _ Q (cap.diag_degree ha)
  · intro t v y
    rw [Function.comp_apply,last,W_row]
  · rw [Function.comp_apply,first]; exact h.2.2.1
  · rw [Function.comp_apply,first]; exact h.2.2.2

theorem translated_zero (ha : 2 ≤ a) (hd : 2 ≤ d)
    (D : Data (Joint (2*a) (2*d)) (2*a) (2*d)) (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (b : Fin (2*a)) (c : Fin (2*d)) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Table (Joint (2*a) (2*d)) d d} (h : TranslatedMember D b c J) : J = 0 := by
  let _ := charP_genField_zmod2 (2*a+2*d)
  have : Nonempty (Fin (2*a+2*d)) := ⟨⟨0,by omega⟩⟩
  have : Infinite (Joint (2*a) (2*d)) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (Fin (2*a+2*d)) (ZMod 2)) (Joint (2*a) (2*d)))
  have axes : ∀ k l p q, Axis D.x D.u k l × Axis D.u D.x p q := by
    rw [hx,hu]; exact genericAxes _ _
  have ind : Independent D.u := by rw [hu]; exact cols_independent _ _
  apply reduce_to_squares ha hd (D.tournaments adj)
  intro i Q eq nz
  rw [← hx,← hu]
  exact exact_input ha hd D b c axes ind ho adj h eq nz

#print axioms translated_zero
end
end Harborth.EvenStage.OrderOne

