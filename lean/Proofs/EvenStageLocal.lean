import EvenScalarStrong

/-! Card 202, §6 at order two. Once the local (row) brackets vanish,
the two horizontal strips have the full ranges needed by the scalar test.
We use the odd square shift to include the last column exponent. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K)

def rowMoment (J : Coeff K) (k p q l : ℕ) :=
    ∑ r, ∑ i, ∑ j, lagrangeWeight G.u i * lagrangeWeight G.s r * lagrangeWeight G.u j *
      ψ i r j * G.onRows J k (G.u i) (G.u j) (G.s r) *
      (G.u i^p * G.u j^q * G.s r^l)

def rowBracket (J : Coeff K) (k r m l : ℕ) :=
  G.rowMoment ψ J k (r+1) m l + G.rowMoment ψ J k r (m+1) l

def LocalZero (J : Coeff K) :=
  ∀ c ∈ ({1,2} : Finset ℕ), ∀ r < d-c, ∀ m < d+c, ∀ k ≤ a-c, ∀ l ≤ a+c,
    G.rowBracket ψ J k r m l = 0

variable {J : Coeff K}
omit [CharP K 2] in
theorem key_split {r m k l : ℕ} :
    G.functional φ ψ J (r+1) m (k+1) l + G.functional φ ψ J r (m+1) (k+1) l +
    (G.functional φ ψ J (r+1) m k (l+1) + G.functional φ ψ J r (m+1) k (l+1)) =
    G.bracket φ (G.P₀ J (r+1)) k m l + G.bracket φ (G.P₀ J r) k (m+1) l +
    (G.rowBracket ψ J (k+1) r m l + G.rowBracket ψ J k r m (l+1)) := by
  have b (p q : ℕ) :
      G.mom φ (G.P₀ J p) q (k+1) l + G.mom φ (G.P₀ J p) q k (l+1) =
        G.bracket φ (G.P₀ J p) k q l := by
    unfold mom bracket
    rw [← H_add_tri]
    congr 1
    funext x v y
    ring
  simp only [functional,onCols_eq,← b,rowBracket,rowMoment]
  abel

theorem key_horizontal (tiers : AllTiers a d (G.functional φ ψ J)) (localZ : G.LocalZero ψ J)
    (c : ℕ) (hc : c ∈ ({1,2} : Finset ℕ)) (r m k l : ℕ)
    (hr : r < d-c) (hm : m < d+c) (hk : k < a-c) (hl : l < a+c) :
    G.bracket φ (G.P₀ J (r+1)) k m l + G.bracket φ (G.P₀ J r) k (m+1) l = 0 := by
  have e := tiers c (by simp at hc; omega) r hr m hm k hk l hl
  rw [← sub_eq_zero,CharTwo.sub_eq_add,key_split,localZ c hc r hr m hm _ hk _ hl.le,
    localZ c hc r hr m hm _ hk.le _ hl,add_zero,add_zero] at e
  exact e

theorem full_strips (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
    (s : Supported a d J) (tiers : AllTiers a d (G.functional φ ψ J)) (z : G.LocalZero ψ J) :
    (∀ k ≤ a-3, ∀ m ≤ d+1, ∀ l ≤ a+1, G.bracket φ (part a d J (d+1)) k m l = 0) ∧
    (∀ k ≤ a-2, ∀ m ≤ d, ∀ l ≤ a, G.bracket φ (part a d J d) k m l = 0) := by
  have u (k) (hk : k ≤ a-3) (m) (hm : m ≤ d+1) (l) (hl : l ≤ a+1) :
      G.bracket φ (part a d J (d+1)) k m l = 0 := by
    have e := G.key_horizontal φ ψ tiers z 2 (by simp) (d-3) m k l
      (by omega) (by omega) (by omega) (by omega)
    rw [show d-3+1=d-2 by omega,G.P₀_low hd,G.P₀_below _ _ (by omega)] at e
    simpa [bracket,H] using e
  refine ⟨u,?_⟩
  have wide (k) (hk : k ≤ a-2) (m) (hm : m ≤ d+1) (l) (hl : l ≤ a) :
      G.bracket φ (part a d J (d+1)) k m l = 0 := by
    rw [show m = m-(m-d)+(m-d) by omega]
    apply G.odd_step φ ind bin J (d+1) (m-d) k (m-(m-d)) l 0 0 (by omega) (by omega) hl
    intro t ht e g y nz
    have := U_caps (s _ _ _ _ nz)
    exact u _ (by omega) _ (by omega) _ (by omega)
  intro k hk m hm l hl
  have e := G.key_horizontal φ ψ tiers z 1 (by simp) (d-2) m k l
    (by omega) (by omega) (by omega) (by omega)
  rw [show d-2+1=d-1 by omega,G.P₀_high hd,G.P₀_low hd,wide k hk _ (by omega) l hl,
    add_zero] at e
  refine Eq.trans ?_ e
  conv_lhs => rw [← add_zero (G.bracket _ _ _ _ _),← mul_zero G.τ,← wide k hk m (by omega) l hl]
  simp only [bracket,H,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem Solution.local_zero [Infinite K] {D : Data K (2*a) (2*d)} {r : Fin (2*a)} {t : Fin (2*d)}
    (ha : 3 ≤ a) (hd : 3 ≤ d) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (ind : (grid D ha hd).Independent) (cols : (grid D ha hd).IndependentCols)
    (sol : Solution D r t J) (z : (grid D ha hd).LocalZero (OrderOne.Vmask D r) J) :
    J = 0 := by
  obtain ⟨u,w⟩ := (grid D ha hd).full_strips _ _ ha hd ind (bits D r t) sol.support (sol.keys ha hd) z
  exact sol.strong ha hd ho adj ind cols u w

#print axioms Solution.local_zero
end
end Harborth.EvenScalar.Grid
