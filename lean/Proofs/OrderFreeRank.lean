import OrderFreeTransfer
import OrderBasisRank
import OrderFreeBounds

namespace Harborth.OrderFree
open Finset Module
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K] {n : ℕ}
variable (A : Axis (2*n)) (u : Fin (2*n) → K)

section Even
variable (P : Axis (2*n)) (s : Fin (2*n) → K)

theorem even_count (hn : 2 ≤ n) (ha : A.side.card = n) (hp : P.side.card = n)
    (hu : AlgebraicIndependent (ZMod 2) u) (hs : AlgebraicIndependent (ZMod 2) s) :
    (support n).card ≤ finrank K (system A P u s n n) +
      n*(n-1)*(n*(n-1)) + (n+1).choose 2 * (n+1).choose 2 := by
  obtain ⟨π,θ,h⟩ := compress A P u s rfl (.inl ⟨rfl,rfl⟩) hn ha hp hu hs
  have rank := system_rank A P u s n n π θ fun c x y => ⟨x,h c x y⟩
  rw [near_even A ha,near_even P hp] at rank
  exact rank

theorem even_failure (hn : 15 ≤ n) (ha : A.side.card = n) (hp : P.side.card = n)
    (hu : AlgebraicIndependent (ZMod 2) u) (hs : AlgebraicIndependent (ZMod 2) s) :
    55 ≤ finrank K (system A P u s n n) :=
  even_minimum hn (even_count A u P s (by omega) ha hp hu hs)
end Even

section Odd
variable (P : Axis (2*n+1)) (s : Fin (2*n+1) → K)

theorem odd_count (hn : 2 ≤ n) (ha : A.side.card = n) (hp : P.side.card = n+1)
    (hu : AlgebraicIndependent (ZMod 2) u) (hs : AlgebraicIndependent (ZMod 2) s) :
    (support n).card ≤ finrank K (system A P u s n (n+1)) +
      n^2*(n*(n-1)) + (n+1).choose 2 * (n+2).choose 2 := by
  obtain ⟨π,θ,h⟩ := compress A P u s rfl (.inr ⟨rfl,rfl⟩) hn ha hp hu hs
  have rank := system_rank A P u s n (n+1) π θ fun c x y => ⟨x,h c x y⟩
  rw [near_even A ha,near_odd P hp] at rank
  exact rank

theorem odd_failure (hn : 33 ≤ n) (ha : A.side.card = n) (hp : P.side.card = n+1)
    (hu : AlgebraicIndependent (ZMod 2) u) (hs : AlgebraicIndependent (ZMod 2) s) :
    1837 ≤ finrank K (system A P u s n (n+1)) :=
  odd_minimum hn (odd_count A u P s (by omega) ha hp hu hs)

theorem kernel_lower (hn : 2 ≤ n) (ha : A.side.card = n) (hp : P.side.card = n+1)
    (hu : AlgebraicIndependent (ZMod 2) u) (hs : AlgebraicIndependent (ZMod 2) s) :
    (n:ℤ)^4 - 32*n^3 - 13*n^2 + 8*n ≤ 12*(finrank K (system A P u s n (n+1)):ℤ) :=
  odd_bound hn (odd_count A u P s hn ha hp hu hs)
end Odd

#print axioms odd_failure
#print axioms kernel_lower
#print axioms even_failure
end
end Harborth.OrderFree
