import EvenStageLocalProof
/-! A common change to every local mask does not affect ordinary
keys. One of the two row powers is below the interpolation threshold. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K)
variable (C : Fin (2*d) → Fin (2*d) → K) {J : Coeff K}

lemma double_low (s : Supported a d J) {k l : ℕ} (lo : k+l < 2*a) (u v : K) :
    (∑ b, lagrangeWeight G.s b * G.onRows J k u v (G.s b) * G.s b^l) = 0 := by
  simp only [onRows,poly,part,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let z := J f i.1 i.2.1 i.2.2
  by_cases nz : z = 0
  · unfold z at nz; simp [term,nz]
  have cap := (s _ _ _ _ nz).1
  unfold caps at cap
  have e :
      (∑ p, lagrangeWeight G.s p * G.s p ^ (k+i.1.val)) *
      (∑ b, lagrangeWeight G.s b * G.s b ^ (l+i.2.2.val)) * (u^f.val*z*v^i.2.1.val) = 0 := by
    rcases show k+i.1.val ≤ 2*a-2 ∨ l+i.2.2.val ≤ 2*a-2 by omega with h|h
    · rw [((Deg.power (K:=K) _).mono h).sum G.hs G.row,zero_mul,zero_mul]
    rw [((Deg.power (K:=K) _).mono h).sum G.hs G.row,mul_zero,zero_mul]
  rw [← e,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by unfold term z; ring

def commonShift : Fin (2*d) → Fin (2*a) → Fin (2*d) → K :=
  fun i b j => ψ i b j - C i j

lemma common_key (s : Supported a d J) {k l : ℕ} (lo : k+l < 2*a) (p q : ℕ) :
    G.functional φ (commonShift ψ C) J p q k l = G.functional φ ψ J p q k l := by
  simp only [functional,commonShift,mul_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  apply sub_eq_self.mpr
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← mul_zero (lagrangeWeight G.u i * lagrangeWeight G.u j * C i j * (G.u i^p * G.u j^q)),
    ← G.double_low s lo (G.u i) (G.u j),Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem common_tiers (s : Supported a d J) (t : AllTiers a d (G.functional φ ψ J)) :
    AllTiers a d (G.functional φ (commonShift ψ C) J) := by
  intro c hc r hr m hm k hk l hl
  rw [G.common_key _ _ _ s (by omega : k+1+l < 2*a),
      G.common_key _ _ _ s (by omega : k+1+l < 2*a),
      G.common_key _ _ _ s (by omega : k+(l+1) < 2*a),
      G.common_key _ _ _ s (by omega : k+(l+1) < 2*a)]
  exact t c hc r hr m hm k hk l hl

theorem Solution.common_ordered [Infinite K] [CharP K 2]
    {D : Data K (2*a) (2*d)} {r : Fin (2*a)} {t : Fin (2*d)}
    (ha : 3 ≤ a) (hd : 3 ≤ d) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (ind : (grid D ha hd).Independent) (cols : (grid D ha hd).IndependentCols)
    (sol : Solution D r t J) (h : RowOrders (commonShift (OrderOne.Vmask D r) C)) : J = 0 := by
  let H := grid D ha hd
  have keys := H.common_tiers _ _ C sol.support (sol.keys ha hd)
  have z := H.ordered_zero _ h ha hd ind (bits D r t) sol.support keys
  obtain ⟨u,w⟩ := H.full_strips _ _ ha hd ind (bits D r t) sol.support keys z
  exact sol.strong ha hd ho adj ind cols u w

#print axioms Solution.common_ordered
end
end Harborth.EvenScalar.Grid
