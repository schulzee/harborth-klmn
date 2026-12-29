import TwoOdd47Moves
import Full47Parity

/-! R98 Proposition 4.7 and reduction to Lemma 4.8 and Theorem 5.1. -/
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed
open Harborth.TwoEven47.TraceSystem
open Finset Module Harborth.EvenStage.Positive.Filtration
open Harborth.TripArc Harborth.MainConjecture
open Harborth.Even47 (F)
noncomputable section
variable {a h d n : ℕ}
set_option maxHeartbeats 1200000

theorem list_sum [Infinite (K a h)] (B : B1 a h (2*d)) (b : Fin (2*d)) (u : Fin (2*d) → K a h)
    (ha : 2 ≤ a) (hu : Function.Injective u) :
    (∑ j ∈ range d, TwoEven47.cost (2*d)
      (w (D u (TwoEven47.graphs ((cut B).cells.block Mixed.labels b)))) j) - second B b u d ≤
      (cut B).count - (z (2*ThreeOdd47.k a h) : ℤ)*z (2*d) := by
  let M := (cut B).cells.block Mixed.labels b
  let m := w (D u (TwoEven47.graphs M))
  have ht := (pair_independent a h).comp Sum.inr Sum.inr_injective
  have e := ((cut B).estimate Mixed.labels u (by unfold ThreeOdd47.k; omega) ht hu b).2
  rw [Fintype.card_fin] at e
  change Even47.BipTable.eightVariance (2*d) m ≤ _ at e
  have eq := TwoEven47.cost_sum (2*d) m
  rw [Even47.Parity.eps_two,show 2*d/2=d by omega] at eq
  have mid := TwoEven47.list_cost u M hu (t:=0) (by omega)
  rw [show 2*d/2=d by omega,Nat.sub_zero,TwoEven47.dual_dim u M hu (by omega),
    show 2*d-d=d by omega] at mid
  change TwoEven47.cost (2*d) m 0 = _ at mid
  push_cast at mid
  change (∑ j ∈ range d, TwoEven47.cost (2*d) m j) - D u (TwoEven47.graphs M) d ≤ _
  linarith only [mid,eq,e]

theorem reduction (B : B1 a h (2*d)) (ha : 2 ≤ a) (hh : 2 ≤ h) (hd : 1 ≤ d) :
    excess B - (∑ j ∈ range (min a h), s B j) ≤ ThreeOdd47.gap B := by
  obtain ⟨u,hu,hg⟩ := outer_nodes (a:=a) (d:=h) (2*d) (by omega)
  let b : Fin (2*d) := ⟨0,by omega⟩
  let : Infinite (K a h) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (T a h ⊕ T a h) F) (K a h))
  have h₁ := initial (RingHom.id _) B u hu b
  change tau a h (2*d) ≤ TwoEven47.mix B (ix a h) + total B u 0 d at h₁
  have h₂ := path B b u ha hh hu hg
  have h₃ := list_sum B b u ha hu
  have h₄ : (∑ j ∈ range d, fee B j) ≤ ∑ j ∈ range (min a h), s B j := by
    unfold fee
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun j hj => mem_range.mpr (mem_filter.mp hj).2
    · exact fun _ _ _ => Int.natCast_nonneg _
  rw [ThreeOdd47.gap,full_count,split_H]
  unfold excess
  linarith only [h₁,h₂,h₃,h₄]

theorem cost_hub (B : B1 a h n) (v : Fin n) : cost (hub v B) 0 = cost B v := by
  have e : test (hub v B) 0 = test B v := by funext l m L M;exact test_hub v B l m L M
  have A (j : ℕ) : SA (hub v B) 0 j = SA B v j := by rw [SA,e,SA]
  have C (j : ℕ) : SB (hub v B) 0 j = SB B v j := by rw [SB,e,SB]
  have a' (j : ℕ) : sigmaA (hub v B) 0 j = sigmaA B v j := by unfold sigmaA; rw [A]
  have b' (j : ℕ) : sigmaB (hub v B) 0 j = sigmaB B v j := by unfold sigmaB; rw [C]
  simp only [cost,a',b']

theorem mixed (pairs_bound : PairBound) (grid : SingleGrid) : Full47.Mixed := by
  intro a h d ha hh hd
  obtain ⟨G,eq⟩ := minimum_witness (2*a+1) (2*h+1) (2*d)
  obtain ⟨B,hb⟩ := realizeTotal (by omega) (by omega) (by omega) G
  let v : Fin (2*d) := ⟨0,by omega⟩
  have p : (∑ j ∈ range (min a h), s B j) ≤ cost B v :=
    sum_le_sum fun j hj => pairs_bound (by omega) (by omega) B v j (mem_range.mp hj)
  have q := grid (by omega) (by omega) (hub v B)
  rw [cost_hub] at q
  change cost B v ≤ excess B at q
  have r := reduction B (by omega) (by omega) (by omega)
  unfold ThreeOdd47.gap ThreeOdd47.total at r
  exact le_antisymm (cr_le_H ..) ((show H (2*a+1) (2*h+1) (2*d) ≤ fullCount B by omega).trans
    (hb.trans_eq eq))

#print axioms reduction
#print axioms mixed
end
end Harborth.TwoOdd47
