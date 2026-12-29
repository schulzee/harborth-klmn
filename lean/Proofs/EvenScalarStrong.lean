import EvenScalarSolution
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
theorem extend_U_strong (ind : G.Independent) (bin : Binary φ)
    {J : Coeff K} (s : Supported a d J) (ha : 3 ≤ a)
    (br : ∀ k ≤ a-3, ∀ m ≤ d+1, ∀ l ≤ a+1, G.bracket φ (part a d J (d+1)) k m l = 0) :
    G.Extended φ (part a d J (d+1)) := by

  let P := part a d J (d+1)
  have first (h : ℕ) (hh : h ≤ 2) : G.Square φ (times P 0 h) := by
    apply G.square_input
    intro e g y nz
    have := U_caps (s _ _ _ _ nz)

    exact br _ (by omega) _ (by omega) _ (by omega)
  have lift (b : ℕ) (sq : ∀ h ≤ 2, G.Square φ (times P b h))
      (k m l : ℕ) (hk : k < a) (hm : m < d) (hl : l ≤ a+1) :
      G.bracket φ P (k+b) m l = 0 := by
    rcases le_or_gt l a with t|t
    · exact G.bracket_shift φ ind bin (sq 0 (by decide)) (sq 1 (by decide)) hk hm t
    obtain rfl : l = a+1 := by omega
    exact G.bracket_shift φ ind bin (sq 1 (by decide)) (sq 2 (by decide)) hk hm le_rfl
  have second (h : ℕ) (hh : h ≤ 2) : G.Square φ (times P 1 h) := by
    apply G.square_input
    intro e g y nz
    have := U_caps (s _ _ _ _ nz)
    exact lift 0 first _ _ _ (by omega) (by omega) (by omega)
  intro k hk m hm l hl
  rcases lt_or_eq_of_le hk with t|t
  · exact lift 0 first k m l t hm hl
  rw [show k = a-1+1 by omega]
  exact lift 1 second _ _ _ (by omega) hm hl


theorem move_above {P : Tri K}
    (b : ∀ k ≤ a-2, ∀ m < d, ∀ l ≤ a, G.bracket φ P k m l = 0)
    (m : ℕ) (hm : m < d) (e h : ℕ) (he : e ≤ a-1) (hh : h+(e-(a-3)) ≤ a+1) :
    G.mom φ P m e h = G.mom φ P m (min e (a-3)) (h+(e-(a-3))) := by
  induction e generalizing h with
  | zero => simp
  | succ e ih =>
    by_cases le : e+1 ≤ a-3
    · simp [min_eq_left le,Nat.sub_eq_zero_of_le le]
    have shift : G.mom φ P m (e+1) h = G.mom φ P m e (h+1) := by
      rw [← sub_eq_zero,CharTwo.sub_eq_add]
      unfold mom
      rw [← H_add_tri,← b e (by omega) m hm h (by omega)]
      unfold bracket
      congr 1
      funext x v y
      ring
    rw [shift,ih (h+1) (by omega) (by omega)]
    congr 1 <;> omega

theorem high_moment (ha : 3 ≤ a) (hd : 3 ≤ d) {J : Coeff K} (s : Supported a d J)
    {P : Tri K} (b : ∀ k ≤ a-2, ∀ m < d, ∀ l ≤ a, G.bracket φ P k m l = 0) :
    G.H φ (fun x v y => y * (P x v y * Δ a d J (d-1) x v y)) = 0 := by
  unfold Δ
  simp only [Finset.mul_sum,mul_add]
  rw [H_sum]
  apply Finset.sum_eq_zero
  intro g _
  rw [H_sum]
  apply Finset.sum_eq_zero
  intro e _
  rw [H_sum]
  apply Finset.sum_eq_zero
  intro h _
  rw [H_add_tri,mom_term,mom_term,corr_high s hd]
  by_cases z : A J (d-1) g e h = 0
  · simp [z]
  have := A_high s hd z
  rw [G.move_above φ b g (by omega) _ _ (by omega) (by omega),
    show h.val+1+(e.val-(a-3)) = h.val+(e.val-(a-3))+1 by omega,
    CharTwo.add_self_eq_zero]

theorem X_strong [Infinite K] (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
    {J : Coeff K} (s : Supported a d J) (alt : Alternating a J (d-2))
    (u : ∀ k ≤ a-3, ∀ m ≤ d+1, ∀ l ≤ a+1, G.bracket φ (part a d J (d+1)) k m l = 0)
    (w : ∀ k ≤ a-2, ∀ m ≤ d, ∀ l ≤ a, G.bracket φ (part a d J d) k m l = 0) :
    G.X φ J = 0 := by
  have ext := G.extend_U_strong φ ind bin s ha u
  let P : Tri K := fun x v y => part a d J d x v y + G.τ * part a d J (d+1) x v y
  have b : ∀ k ≤ a-2, ∀ m < d, ∀ l ≤ a, G.bracket φ P k m l = 0 := by
    intro k hk m hm l hl
    rw [← show G.bracket φ (part a d J d) k m l +
          G.τ * G.bracket φ (part a d J (d+1)) k m l = 0 by
            rw [w _ hk _ (by omega) _ hl,ext _ (by omega) _ hm _ (by omega),mul_zero,add_zero]]
    simp only [P,bracket,H,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun j _ => by ring
  unfold X scalar
  simp only [mul_add]
  rw [H_add_tri,G.delta_moment φ ha hd s alt ext,G.high_moment φ ha hd s b,add_zero]

open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2
theorem Solution.strong [Infinite K] {D : Data K (2*a) (2*d)} {r : Fin (2*a)} {t : Fin (2*d)}
    (ha : 3 ≤ a) (hd : 3 ≤ d) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (ind : (grid D ha hd).Independent) (cols : (grid D ha hd).IndependentCols)
    {J : EvenScalar.Coeff K} (sol : Solution D r t J)
    (u : ∀ k ≤ a-3, ∀ m ≤ d+1, ∀ l ≤ a+1,
      (grid D ha hd).bracket (OrderOne.Pmask D r t) (part a d J (d+1)) k m l = 0)
    (w : ∀ k ≤ a-2, ∀ m ≤ d, ∀ l ≤ a,
      (grid D ha hd).bracket (OrderOne.Pmask D r t) (part a d J d) k m l = 0) :
    J = 0 := by
  have E := sol.inputs ha hd ho adj ind cols
  have p := E.premises ha hd ind (bits D r t)
  apply (sol.detect ha hd ho adj ind cols).mp
  exact X_strong _ _ ha hd ind (bits D r t) sol.support
    (p.diagonal 0 (fun _ lt => by omega) (.inl rfl)) u w

#print axioms Solution.strong
end
end Harborth.EvenScalar.Grid
