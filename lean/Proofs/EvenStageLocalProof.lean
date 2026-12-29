import EvenStageLocalRows
/-! Local ordered-mask criterion in the row orientation on T₂.
We use the upper column square between the two row projections. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K) {J : Coeff K}

theorem low_key (tiers : AllTiers a d (G.functional φ ψ J))
    {c r m k l : ℕ} (hc : c ≤ 2) (hr : r < d-c) (hm : m < d+c)
    (hk : k < a-c) (hl : l < a+c) (low : r < d-2)
    (prev : G.rowBracket ψ J k r m (l+1) = 0) :
    G.bracket φ (G.P₀ J (r+1)) k m l = G.rowBracket ψ J (k+1) r m l := by
  have e := tiers c hc r hr m hm k hk l hl
  have z : G.bracket φ (G.P₀ J r) k (m+1) l = 0 := by
    simp [G.P₀_below _ _ low,bracket,H]
  rw [← sub_eq_zero,CharTwo.sub_eq_add,key_split,z,prev,add_zero,add_zero,
    ← CharTwo.sub_eq_add,sub_eq_zero] at e
  exact e

variable {ψ} (R : RowOrders ψ)
include R
theorem ordered_rows (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
    (s : Supported a d J) (tiers : AllTiers a d (G.functional φ ψ J)) :
    ∀ k < a, ∀ b ∈ R.I, (fun u v => G.onRows J k u v (G.s b)) = 0 := by
  have low (k : ℕ) (hk : k+3 ≤ a) (r m l) : G.rowBracket ψ J k r m l = 0 := by
    simp [rowBracket,rowMoment,G.onRows_zero s.start (by omega : k+3 ≤ a+0)]
  have top := G.row_extend R s (c:=2) (k:=a-3+1) (by decide) le_rfl (by omega) (by
    intro r hr m hm l hl
    rw [← G.low_key φ ψ tiers (c:=2) le_rfl (by omega) hm (by omega) (by omega)
      (by omega) (low (a-3) (by omega) _ _ _)]
    simp [G.P₀_below J (r+1) (by omega),bracket,H])
  have upper (k) (hk : k ≤ a-3) (m) (hm : m < d+2) (l) (hl : l < a+2) :
      G.bracket φ (part a d J (d+1)) k m l = 0 := by
    have e := G.low_key φ ψ tiers (c:=2) (r:=d-3) le_rfl (by omega) hm (by omega) hl
      (by omega) (low k (by omega) _ _ _)
    rw [show d-3+1=d-2 by omega,G.P₀_low hd] at e
    rw [e]
    by_cases h : k=a-3
    · subst k; exact top.2 _ (by omega) _ hm _
    exact low _ (by omega) _ _ _
  have next := G.row_extend R s (c:=1) (k:=a-2+1) le_rfl (by decide) (by omega) (by
    intro r hr m hm l hl
    have prev : G.rowBracket ψ J (a-2) r m (l+1) = 0 := by
      rw [show a-2=a-3+1 by omega]
      exact top.2 _ (by omega) _ (by omega) _
    rw [← G.low_key φ ψ tiers (c:=1) (by decide) (by omega) hm (by omega) (by omega)
      (by omega) prev]
    by_cases h : r+1 < d-2
    · simp [G.P₀_below J (r+1) h,bracket,H]
    rw [show r+1 = d-2 by omega,G.P₀_low hd]
    apply G.odd_step φ ind bin J (d+1) 0 (a-2) m l 0 0 (by omega) (by omega) hl
    intro t ht e g y nz
    have := U_caps (s _ _ _ _ nz)
    exact upper _ (by omega) _ (by omega) _ (by omega))
  intro k hk b hb
  by_cases t : k+3 ≤ a
  · rw [G.onRows_zero s.start (by omega : k+3 ≤ a+0)]
    rfl
  rcases show k=a-3+1 ∨ k=a-2+1 by omega with h|h
  · rw [h]; exact top.1 b hb
  rw [h]; exact next.1 b hb

theorem ordered_zero (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
    (s : Supported a d J) (tiers : AllTiers a d (G.functional φ ψ J)) :
    G.LocalZero ψ J := by
  intro c hc r hr m hm k hk l _
  simp at hc
  rw [G.row_test_eq R s (by omega : 1 ≤ c) (by omega) (by omega) hr hm]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b ∈ R.I
  · rw [localValue,G.ordered_rows φ R ha hd ind bin s tiers k (by omega) b hb]
    simp [localTest,tested]
  simp [localValue,R.outside b hb,localTest]

omit R in
theorem Solution.ordered [Infinite K] {D : Data K (2*a) (2*d)} {r : Fin (2*a)} {t : Fin (2*d)}
    (ha : 3 ≤ a) (hd : 3 ≤ d) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (ind : (grid D ha hd).Independent) (cols : (grid D ha hd).IndependentCols)
    (sol : Solution D r t J) (h : RowOrders (OrderOne.Vmask D r)) : J = 0 :=
  sol.local_zero ha hd ho adj ind cols
    ((grid D ha hd).ordered_zero _ h ha hd ind (bits D r t) sol.support (sol.keys ha hd))

#print axioms ordered_rows
#print axioms Solution.ordered
end
end Harborth.EvenScalar.Grid
