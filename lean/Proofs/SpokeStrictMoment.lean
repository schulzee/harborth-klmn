import SpokeStrictRaw
import SpokeBalanceChain
import SpokeBalanceTree
import SpokeCoupledCycle
import ParallelSmallOddSeries

/-! Beyond the trace, each grid factor is a cycle. The moving return
removes the dependence of its pairing on the chosen center, leaving
one barycentric power sum of strictly subcritical degree. -/
namespace Harborth.BasePaper.Spoke
open Polynomial Finset Harborth.ParallelSmallOdd Pencil Coupled
noncomputable section
variable {a d h m n : ℕ} {K : Type} [Field K] [CharP K 2]
variable (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (F : PolyMat K a d h)

variable (hd : 0 < d) (ht : ∀ j, G.t j ≠ 0)

include hd ht in
theorem high_constant (rev : Bool) (N ax ay β e : ℕ)
    (hx : ax < d) (hy : ay ≤ a) (hb : β < a+d)
    (p q : Index a d h) (l : ℕ) (hl : l ≤ N) (hq : h+e < q.k) :
    ∃ c : K, ∀ i, crossForm G D rev i N ax ay β e p q l = c := by
  let A := fun v => (ret G N ax ay p.j v).coeff l
  let B := fun v : Cell a d => shifted G q β e v.1 v.2
  have b0 : marg B = 0 := by
    funext u
    cases u with
    | inl i => exact shifted_row G q β e hd hb hq ht i
    | inr j => exact shifted_col G q β e hd hb hq ht j
  refine ⟨∑ u, ∑ v, A u * B v * (if rev then D.matrix K (.inl v) (.inl u)
    else D.matrix K (.inl u) (.inl v)),?_⟩
  intro i
  have hA := chain_marg G N ax ay p.j l i (Coupled.cycle G N ax ay p.j l i hx hy p.hj hl)
  exact mixed_cycle_balance D i rev _ A B hA b0

variable (hz : Function.Injective z) (ord : Orders F m n) (small : m ≤ n)
include hd ht hz ord small
theorem discard (rev : Bool) (ax ay β e r : ℕ)
    (hx : ax < d) (hy : ay ≤ a) (hb : β < a+d) (he : 0 < e) (em : e ≤ m) (hr : r < h+e)
    (p q : Index a d h) (t : ℕ) (drop : ¬ (q.k = h+e ∧ t = m-e)) :
    ∑ i, wt z r i * raw G z D F rev i (m-e) ax ay β e p q t = 0 := by
  by_cases h0 : (F p q).coeff t = 0
  · simp [raw,h0]
  by_cases le : t + (p.k-h) + (h-q.k) ≤ m-e
  · obtain ⟨lo,hi⟩ := ord.mixed h0
    have hq : h+e < q.k := by omega
    obtain ⟨c,ec⟩ := high_constant G D hd ht rev (m-e) ax ay β e hx hy hb p q
      (m-e-(t+(p.k-h)+(h-q.k))) (by omega) hq
    let k := p.k+(m-e-(t+(p.k-h)+(h-q.k)))
    have hk : r+k < 2*h := by unfold k; omega
    simp only [raw,if_pos le,ec]
    have eq (i) : wt z r i * ((F p q).coeff t * z i ^ k * c) =
        wt z r i * z i ^ k * ((F p q).coeff t * c) := by ring
    change ∑ i, wt z r i * ((F p q).coeff t * z i ^ k * c) = 0
    simp_rw [eq,← sum_mul,weight_power hz _ _ hk.le,if_neg hk.ne,zero_mul]
  simp [raw,le]

#print axioms discard
end
end Harborth.BasePaper.Spoke
