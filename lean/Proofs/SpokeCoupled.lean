import SpokeCoupledPair

/-! Proposition 5.2. Both equations use monomial tests. Their spans
give the polynomial boxes without any degree restrictions on the
deformation parameter. -/
namespace Harborth.BasePaper.Spoke.Coupled
open Harborth.ParallelSmallOdd Finset Polynomial Pencil
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d h m n L : ℕ}
  {F : PolyMat K a d h} {z : Fin (2*h+1) → K}
  {G : Grid K (2*a+1) (2*d)} {D : TripArc.Stars (2*a+1) (2*d) (2*h+1)}

theorem terminal (ord : Orders F m n) (strict : n < m) (hz : Function.Injective z)
    (van : Vanish G z D F) (hd : 0 < d) (ht : ∀ j, G.t j ≠ 0)
    (depth : ∀ p q, U F n p q ≠ 0 → h ≤ p.k+L) :
    Terminal G D (U F n) L := by
  intro i₀ j₀ α bx by' hα hx' hy'
  let x := min α (d-1)
  let y := α - (d-1)
  have hx : x < d := by unfold x; omega
  have hy : y ≤ a := by unfold y; omega
  have xy : x+y = α := by unfold x y; omega
  refine Eq.trans ?_ (pair_return ord strict hz van ht L x y bx by' hx hy hx' hy')
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases e : U F n p q = 0
  · simp [e]
  have cap := depth p q e
  have lim := ord.support strict e
  by_cases eq : p.k+L = h
  swap
  · rw [if_neg eq,if_neg (by omega : ¬p.k+L ≤ h)]
  rw [if_pos eq,if_pos eq.le,show h-L-p.k = 0 by omega]
  have c := cycle G (n-L) x y p.j 0 (0 : Fin (2*h+1)) hx hy p.hj (Nat.zero_le _)
  have hm := chain_marg G _ _ _ _ _ _ c
  have mv : moving G (n-L) x y p.j 0 = G.spoke α p.j := by
    rw [← xy]
    exact funext (moving_zero G _ _ _ _ hx hy p.hj)
  rw [tree D i₀ j₀ (fun v => (ret G (n-L) x y p.j v).coeff 0) _ (second_marg G q bx by' L hx' hy' (by omega) ht),hm,mv]

theorem grid_only (ord : Orders F m n) (strict : n < m) (hz : Function.Injective z)
    (van : Vanish G z D F) (ht : ∀ j, G.t j ≠ 0) (L : ℕ) :
    GridOnly G D (U F n) L := by
  intro b ax ay bx by' _ hx hy hx' hy'
  refine Eq.trans ?_ (pair_return ord strict hz van ht b ax ay bx by' hx hy hx' hy')
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases e : U F n p q = 0
  · simp [e]
  have le : h-b-p.k ≤ n-b := by
    unfold U at e
    split at e
    · omega
    contradiction
  simp_rw [ret_coeff G _ _ _ _ _ _ le]

theorem coupled_orders (ord : Orders F m n) (strict : n < m) (hz : Function.Injective z)
    (van : Vanish G z D F) (hd : 0 < d) (ht : ∀ j, G.t j ≠ 0)
    (depth : ∀ p q, U F n p q ≠ 0 → h ≤ p.k+L) :
    Incidence G (U F n) L ∧ Terminal G D (U F n) L ∧ GridOnly G D (U F n) L :=
  ⟨incidence ord strict hz van hd depth, terminal ord strict hz van hd ht depth,
    grid_only ord strict hz van ht L⟩

#print axioms terminal
#print axioms grid_only
#print axioms coupled_orders
end
end Harborth.BasePaper.Spoke.Coupled
