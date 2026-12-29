import EvenScalarIdentity
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

/-- #204 (B), expanded over the polynomial quotient coefficients C p q e h.
The second column exponent may exceed d. -/
def S (a d : ℕ) (C : Coeff K) (Z : ℕ → ℕ → ℕ → K) :=
  ∑ p : Fin (d+2), ∑ q : Fin (2*d+2), ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    if q.val < p.val then C p q e h * Z p q (e.val+h.val+1) else 0

def W (C : Coeff K) (P : ℕ → Tri K) :=
  ∑ p : Fin (d+2), ∑ q : Fin (2*d+2), ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    C p q e h * G.mom φ (P p) q e (h.val+1)

def StageC (P : ℕ → Tri K) (Z : ℕ → ℕ → ℕ → K) :=
  ∀ p ≤ d, ∀ q < d, ∀ k < a, ∀ l ≤ a,
    Z p q (k+l) = G.mom φ (P p) q k l + G.mom φ (P q) p k l

/-- The second square only uses the caps from column division,
(C) for j = 1, and vanishing below the first nonzero P₁ coefficient. -/
theorem second_square (ha : 3 ≤ a) (hd : 3 ≤ d)
    {C : Coeff K} {P : ℕ → Tri K} {Z : ℕ → ℕ → ℕ → K}
    (caps : ∀ p q e h, C p q e h ≠ 0 →
      p < d ∧ p+q+4 ≤ 2*d ∧ e+h+2 ≤ 2*a ∧ (p = d-1 → e+3 ≤ a ∧ h+4 ≤ a))
    (below : ∀ p < d-1, P p = 0) (st : G.StageC φ P Z) :
    S a d C Z = G.W φ C P := by
  unfold S W
  repeat' first | apply Finset.sum_congr rfl; intro _ _
  rename_i p _ q _ e _ h _
  by_cases z : C p q e h = 0
  · simp [z]
  obtain ⟨hp,hq,sum,top⟩ := caps _ _ _ _ z
  by_cases lo : p.val < d-1
  · rw [below p lo]
    split
    next lt =>
      have eq : Z p q (e.val+h.val+1) = 0 := by
        let n := e.val+h.val+1
        rw [show e.val+h.val+1 = n-a+min n a by dsimp [n]; omega,
          st p (by omega) q (by omega) _ (by dsimp [n]; omega) _ (by omega),
          below p lo,below q (by omega)]
        simp [mom,H]
      simp [eq,mom,H]
    simp [mom,H]
  have := top (by omega)
  rw [if_pos (by omega),Nat.add_assoc e.val,
    st p (by omega) q (by omega) _ (by omega) _ (by omega),below q (by omega)]
  simp [mom,H]

#print axioms second_square
end
end Harborth.EvenScalar.Grid
