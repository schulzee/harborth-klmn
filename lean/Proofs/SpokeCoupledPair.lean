import SpokeCoupledVanish
import SpokeBalanceTree
import SpokeBalanceChain
import SpokeBalance
namespace Harborth.BasePaper.Spoke.Coupled
open Harborth.ParallelSmallOdd Finset Polynomial Pencil
noncomputable section
variable {K : Type} [Field K] {a d h m n b : ℕ}
  {F : PolyMat K a d h} {z : Fin (2*h+1) → K}
  {G : Grid K (2*a+1) (2*d)} {D : TripArc.Stars (2*a+1) (2*d) (2*h+1)}

private lemma swap_two {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (f : I → I → J → S → K) :
    (∑ p, ∑ q, ∑ u, ∑ v, f p q u v) = ∑ u, ∑ v, ∑ p, ∑ q, f p q u v := by
  have eq := sum_comm (s := (univ : Finset (I × I))) (t := (univ : Finset (J × S)))
    (f := fun p u => f p.1 p.2 u.1 u.2)
  simpa only [Fintype.sum_prod_type] using eq

variable [CharP K 2]

lemma mixed_sum (van : Vanish G z D F) (N ax ay bx by' b : ℕ) (k : Fin (2*h+1)) :
    (∑ p, ∑ q, bundle F N p q (fun r =>
      ∑ u : Term a d, ∑ v : Cell a d, moving G N ax ay p.j r u *
        coupled G q bx by' b v.1 v.2 * D.matrix K (starC k u) (.inl v)) (z k)) = 0 := by
  simp_rw [bundle_sum]
  rw [swap_two]
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  let c := G.base v.1 v.2 * (G.t v.2^bx * G.s v.1^by') /
    (G.t v.2 + G.s v.1)^b * D.matrix K (starC k u) (.inl v)
  have e (p q : Index a d h) (r) :
      moving G N ax ay p.j r u * coupled G q bx by' b v.1 v.2 * D.matrix K (starC k u) (.inl v) =
      (moving G N ax ay p.j r u * gg q (G.t v.2) (G.s v.1)) * c := by
    unfold c coupled; ring
  simp_rw [e,bundle_mul,← sum_mul]
  by_cases hM : Meets D (starC k u) (.inl v)
  · have e₀ := mixed_vanish van N ax ay k u v hM
    simp_rw [bundle_mul] at e₀
    rw [e₀,zero_mul]
  unfold Meets at hM
  push Not at hM
  simp [c,D.matrix_free hM.1,hM.2]

lemma second_marg (G : Grid K (2*a+1) (2*d)) (q : Index a d h) (bx by' b : ℕ)
    (hx : bx < d+b) (hy : by' ≤ a+b) (hq : h+b < q.k) (ht : ∀ j, G.t j ≠ 0) :
    marg (fun v => coupled G q bx by' b v.1 v.2) = 0 := by
  funext u
  rcases u with i|j
  · exact coupled_row G q bx by' b hx hy hq ht i
  · exact coupled_col G q bx by' b hx hy hq ht j

theorem pair_return (ord : Orders F m n) (strict : n < m) (hz : Function.Injective z)
    (van : Vanish G z D F) (ht : ∀ j, G.t j ≠ 0)
    (b ax ay bx by' : ℕ) (hx : ax < d) (hy : ay ≤ a) (hx' : bx < d+b) (hy' : by' ≤ a+b) :
    (∑ p, ∑ q, if p.k+b ≤ h then U F n p q *
      ∑ i : Cell a d, ∑ j : Cell a d, (ret G (n-b) ax ay p.j i).coeff (h-b-p.k) *
        coupled G q bx by' b j.1 j.2 * D.matrix K (.inl i) (.inl j) else 0) = 0 := by
  by_cases hn : b ≤ n
  swap
  · refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    unfold U
    split_ifs <;> first | omega | simp
  apply top ord strict hz (fun p q r =>
    ∑ i : Cell a d, ∑ j : Cell a d, (ret G (n-b) ax ay p.j i).coeff r *
      coupled G q bx by' b j.1 j.2 * D.matrix K (.inl i) (.inl j))
  intro k
  refine Eq.trans ?_ (mixed_sum van (n-b) ax ay bx by' b k)
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  apply bundle_congr ord strict hn
  intro hq r hr
  have c := cycle G (n-b) ax ay p.j r k hx hy p.hj hr
  exact (mixed_cycle_balance D k false _ _ _ (chain_marg G _ _ _ _ _ k c)
    (second_marg G q bx by' b hx' hy' hq ht)).symm
