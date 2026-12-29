import KTwoInterpolation

/-! K2mn, Lemma 3.1. Use the tensor product of four Lagrange bases.
Index zero denotes the distinguished node on each axis. A coefficient
on the product of the two boundary crosses must vanish by Two.slices. -/
namespace Harborth.Two
open Polynomial Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

open Harborth.Two.Interpolation

/-- For arbitrary distinct labels, the coefficient space embeds linearly
    into tables of the required bidegrees satisfying both slice constraints. -/
theorem spaceEmbed (L : Labels K m n) :
    ∃ F : Space K m n →ₗ[K] T K n, Function.Injective F ∧
      ∀ p, Bounded m (F p) ∧ Slice L (F p) := by
  obtain ⟨a, ha, a0⟩ := subnodes (d := m/2) (by omega) L.x L.hx L.b
  obtain ⟨b, hb, b0⟩ := subnodes (d := (m-1)/2) (by omega) L.x L.hx L.a
  obtain ⟨c, hc, c0⟩ := subnodes (d := n/2) (by omega) L.w L.hw L.s
  obtain ⟨d, hd, d0⟩ := subnodes (d := (n-1)/2) (by omega) L.w L.hw L.t
  obtain ⟨F,inj,bd,_,expand⟩ := interpolate (Space K m n) ha hb hc hd
  refine ⟨F,inj,fun p => ⟨bd p,?_⟩⟩
  · intro x u y v hxy huv
    rw [expand]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h : z.1.1 = 0 ∨ z.1.2 = 0
    · by_cases k : z.2.1 = 0 ∨ z.2.2 = 0
      · rw [(slices K m n p.val).mp p.property z.1 z.2 h k, zero_mul]
      · push Not at k
        rcases huv with rfl | rfl
        · simp [← c0, lag_node hc, Ne.symm k.1]
        · simp [← d0, lag_node hd, Ne.symm k.2]
    · push Not at h
      rcases hxy with rfl | rfl
      · simp [← a0, lag_node ha, Ne.symm h.1]
      · simp [← b0, lag_node hb, Ne.symm h.2]

#print axioms spaceEmbed
end
end Harborth.Two
