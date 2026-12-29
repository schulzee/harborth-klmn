import EvenScalarChain
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable {G : Grid K (2*a) (2*d)} {φ : Mask K (2*a) (2*d)}
variable {P : ℕ → Tri K} {J F : Coeff K} {Z : ℕ → ℕ → ℕ → K}

def AllTiers (a d : ℕ) (F : Coeff K) :=
  ∀ c ≤ 2, ∀ r < d-c, ∀ m < d+c, ∀ k < a-c, ∀ l < a+c,
    F (r+1) m (k+1) l + F r (m+1) (k+1) l = F (r+1) m k (l+1) + F r (m+1) k (l+1)

omit [CharP K 2] in
theorem project_pair {k l m r : ℕ} (hk : k < a-3)
    (proj : ∀ p < d, ∀ q, ∀ t ≤ a-3, ∀ l, F p q t l = G.mom φ (P p) q t l)
    (hr : r+1 < d) :
    F (r+1) m (k+1) l + F r (m+1) (k+1) l +
      (F (r+1) m k (l+1) + F r (m+1) k (l+1)) =
    G.bracket φ (P (r+1)) k m l + G.bracket φ (P r) k (m+1) l := by
  rw [proj _ hr _ (k+1) hk,proj r (by omega) _ (k+1) hk,proj _ hr _ k hk.le,
    proj r (by omega) _ k hk.le]
  unfold mom bracket
  simp only [← H_add_tri]
  congr 1
  funext x v y
  ring

theorem FirstData.brackets (T : G.FirstData φ J F P Z) (hd : 3 ≤ d)
    (keys : AllTiers a d F)
    (proj : ∀ p < d, ∀ q, ∀ t ≤ a-3, ∀ l, F p q t l = G.mom φ (P p) q t l) :
    G.Brackets φ J := by
  apply G.brackets_of_tiers φ hd (F := F)
  · intro r m k l h hk
    rw [project_pair hk proj (by omega)]
    rcases h with rfl|rfl
    · rw [if_pos rfl,show d-3+1 = d-2 by omega,T.low,T.below _ (by omega)]
      simp [bracket,H]
    rw [if_neg (by omega),show d-2+1 = d-1 by omega,T.low,T.high]
    unfold mom bracket w dv
    rw [← H_add_tri]
    congr 1
    funext x v y
    ring
  · intro m hm k hk l hl
    exact keys 2 le_rfl _ (by omega) _ (by omega) _ (by omega) _ (by omega)
  intro m hm k hk l hl
  exact keys 1 (by decide) _ (by omega) _ (by omega) _ (by omega) _ (by omega)

omit [CharP K 2] in
theorem high_alt (hd : 3 ≤ d) (s : Supported a d J) : Alternating a J (d-1) := by
  have z {p q : ℕ} (hp : d-1 ≤ p) (hq : d-1 ≤ q) (x : K) :
      diag a J p q x = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro h _
    have t : A J p q e h = 0 := by
      by_contra nz
      by_cases he : d ≤ p
      · have := A_top s he nz; omega
      rw [show p = d-1 by omega] at nz
      have := A_high s hd nz; omega
    rw [t,zero_mul]
  intro q x
  split
  · rfl
  next nq =>
    rw [z le_rfl (by omega)]
    split
    · rw [z (by omega) le_rfl]
    rfl

#print axioms FirstData.brackets
#print axioms high_alt
end
end Harborth.EvenScalar.Grid
