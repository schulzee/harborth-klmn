import SpokeNoPoleForm
import SpokeStrictPole
import SpokeCoupled

namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Coupled Pencil Finset
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}
    {A : MatrixU K a d h} {F : PolyMat K a d h}

theorem Highest.poleOrder (high : Highest (U F n) L) : PoleOrder F n L := by
  constructor
  · intro p q ne
    have := (high.support p q ne).1
    omega
  · obtain ⟨p,q,ne,e⟩ := high.witness
    exact ⟨p,q,ne,by omega⟩

theorem Highest.grid_nonzero [CharP K 2] [Infinite K]
    (high : Highest A L) (strict : ∀ p q, A p q ≠ 0 → 2*h < p.k+q.k)
    (G : Grid K (2*a+1) (2*d)) (ht : ∀ j, G.t j ≠ 0) (hd : 0 < d) :
    ∃ r i j, highest A L (G.w r) (G.t j) (G.s i) ≠ 0 := by
  by_contra! z
  obtain ⟨r,x,y,e⟩ := Highest.nonzero A strict high
  apply e
  apply (Highest.degree_r A L x y).zero G.distinct (by simp; omega)
  intro t
  apply (Highest.degree_x A strict L (G.w t) y).zero G.ht (by simp; omega)
  intro j
  apply (Highest.degree_y A strict L (G.w t) (G.t j)).zero G.hs (by simp; omega)
  intro i
  rw [Highest.form_eq A strict _ _ _ _ (ht j) (sum_ne G i j),z]

/-- The paired tree/cycle identities, together with a nonzero witness. -/
structure Data (G : Grid K (2*a+1) (2*d)) (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (F : PolyMat K a d h) (m n L : ℕ) : Prop where
  ord : Orders F m n
  strict : n < m
  high : Highest (U F n) L
  bound : L + (m-n) ≤ min a d
  inc : Incidence G (U F n) L
  full : Terminal G D (U F n) L
  grid : GridOnly G D (U F n) L
  ne : ∃ r i j, highest (U F n) L (G.w r) (G.t j) (G.s i) ≠ 0

theorem data_of_reduction [CharP K 2] [Infinite K]
    {G : Grid K (2*a+1) (2*d)} {z : Fin (2*h+1) → K}
    {D : TripArc.Stars (2*a+1) (2*d) (2*h+1)}
    (ha : 0 < a) (hd : 0 < d) (hs : ∀ i, G.s i ≠ 0) (ht : ∀ j, G.t j ≠ 0)
    (hz : Function.Injective z) (red : NoPole.Reduction G D)
    (van : Vanish G z D F) (sy : ∀ p q, F p q = F q p) (ord : Orders F m n) :
    ∃ L, Data G D F m n L := by
  have strict := strict_order G z D F hd ht hz ord sy van
  have nz (r) : G.w r ≠ 0 := by cases r with | inl i => exact hs i | inr j => exact ht j
  obtain ⟨L,high,bound⟩ := NoPole.leading G z D F ha hd nz red van sy ord strict
    (fun depth => terminal ord strict hz van hd ht depth)
  have depth := high.poleOrder.lower
  refine ⟨L,ord,strict,high,bound,incidence ord strict hz van hd depth,
    terminal ord strict hz van hd ht depth,grid_only ord strict hz van ht L,
    high.grid_nonzero ?_ G ht hd⟩
  intro p q ne
  have := ord.support strict ne
  omega

#print axioms data_of_reduction
end
end Harborth.BasePaper.Spoke
