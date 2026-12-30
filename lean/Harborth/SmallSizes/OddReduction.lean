import Harborth.Count.Pairs.Paired
import Harborth.SmallSizes.OddGrid

/-!
# Small sizes: tables with two odd parts of size at least three
The bound `H l m n` for tables with parts `2a+1`, `2h+1` (`a, h ≥ 1`) and each positive third part
(`two_odd_even_B1Pos`, `three_odd_B1Pos`). Paper: `prop:redfirst`, `prop:redpairs`, Section `sec:small`.
-/

namespace Harborth.OddGrid.Mixed
open Harborth.Common (A F)
open Harborth.EvenGrid.TraceSystem
open Finset Polynomial Harborth.Lists.Positive.Filtration Module
noncomputable section
variable {a d n t j : ℕ} (B : B1 a d n) (b : Fin n) (y : Fin n → K a d)
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

theorem diagonalPos {v : ℕ} (B : B1 a d (2*v+1)) (b : O v) (w : O v → K a d)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hw : Function.Injective w) (hg : ∀ i, w i ∈ ground labels) :
    Diagonal (RingHom.id _) B b labels w := by
  intro j hj t ht _
  have hn : t ≤ 2*v+1 := by omega
  have hk : 3 ≤ a+d+1 := by omega
  have hl : Function.Injective (labels (a:=a) (d:=d)) := lin.comp (ix a d).injective
  let : Module.Finite (K a d) (Qtarget B b w t) := by unfold Qtarget Qspace; infer_instance
  let : Module.Finite (K a d) (Ptarget B b w t) := by unfold Ptarget Pspace; infer_instance
  have q := (Submodule.finrank_mono (sup_Q B b w hj (by omega) (by omega) hk hw hn)).trans
    (Submodule.finrank_map_le _ _)
  have p := (Submodule.finrank_mono (inf_P B b w hj (by omega) (by omega) hk hw hn)).trans
    (Submodule.finrank_map_le _ _)
  have q' := (Int.ofNat_le.mpr q).trans (beforeQ (cut B) labels w b nodes hg
    (pair_independent a d) (show 2 ≤ a+d+1 by omega) hl hw hn)
  have p' := (Int.ofNat_le.mpr p).trans (beforeP (cut B) labels w b nodes hg
    (pair_independent a d) (show 2 ≤ a+d+1 by omega) hl hw hn)
  refine (rest (RingHom.id _) B w hw hn).trans ?_
  rw [add_comm (dimA _ _ _ _ _ + _),add_comm (D _ _ _)]
  exact add_le_add_left (add_le_add q' p') _

end
end Harborth.OddGrid.Mixed

namespace Harborth.OddGrid
open Finset Harborth.Lists.Positive.Filtration Harborth.Formula
open Harborth.Common (F A BipTable)
noncomputable section
variable {a h d : ℕ} {Z : Type} [Field Z] [CharP Z 2] [Algebra F Z] [Infinite Z]
variable (B : B1 a h (2*d+1)) (v : O d)
variable (t : A (k a h) → Z) (u : O d → Z)

theorem surplus_nonnegPos (ha : 1 ≤ a)
    (ht : AlgebraicIndependent F t) (hu : Function.Injective u) :
    0 ≤ surplus B v t u := by
  have b := ((cut B).estimate t u (by unfold k; omega) ht hu v).2
  rw [Fintype.card_fin] at b
  change BipTable.eightVariance (2*d+1) (degrees B v t u) ≤ 8*outer B at b
  rw [← eight] at b
  unfold surplus
  omega

end
end Harborth.OddGrid

namespace Harborth.OddGrid
open Finset Harborth.Lists.Positive.Filtration Harborth.Formula
open Harborth.Common (F A)
open scoped Classical
noncomputable section
variable {a h n d : ℕ} {Z : Type} [Field Z] [CharP Z 2] [Algebra F Z] [Infinite Z]

variable (B : B1 a h (2*d+1)) (v : O d)
variable (t : A (k a h) → Z) (u : O d → Z)

theorem table_boundPos (ha : 1 ≤ a) (hh : 1 ≤ h)
    (ht : AlgebraicIndependent F t) (hu : Function.Injective u)
    (hs : Stage B v t u) :
    H (2*a+1) (2*h+1) (2*d+1) ≤ total B := by
  have l := transfer B v t u hs
  have m := Slot.pricePos ha hh B v
  have z := surplus_nonnegPos B v t u ha ht hu
  unfold gap at l
  omega

end
end Harborth.OddGrid

namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Harborth.EvenGrid (atNodes drop_ker graphs dualGraphs)
open Finset Module Harborth.Lists.Positive.Filtration
noncomputable section
variable {a h n i t j : ℕ} (B : B1 a h n) (b : Fin n) (u : Fin n → K a h)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

theorem boundsPos (ha : 1 ≤ a) (hh : 1 ≤ h) (hu : Function.Injective u)
    (hg : ∀ i, u i ∈ ground Mixed.labels) (hj : j ≤ min a h) (ht : t ≤ n) :
    total B u j t ≤ first B b u t + D u (pairs B j) t ∧
    D u (pairs B j) t ≤ second B b u t + total B u (j+1) t := by
  have hk : 3 ≤ a+h+1 := by omega
  have hl : Function.Injective (Mixed.labels (a:=a) (d:=h)) := lin.comp (ix a h).injective
  let : Module.Finite (K a h) (Qtarget B b u t) := by unfold Qtarget Qspace; infer_instance
  let : Module.Finite (K a h) (Ptarget B b u t) := by unfold Ptarget Pspace; infer_instance
  have q := (Submodule.finrank_mono (sup_Q B b u hj (by omega) (by omega) hk hu ht)).trans
    (Submodule.finrank_map_le _ _)
  have p := (Submodule.finrank_mono (inf_P B b u hj (by omega) (by omega) hk hu ht)).trans
    (Submodule.finrank_map_le _ _)
  have q' := (Int.ofNat_le.mpr q).trans (beforeQ (cut B) Mixed.labels u b nodes hg
    (pair_independent a h) (show 2 ≤ a+h+1 by omega) hl hu ht)
  have p' := (Int.ofNat_le.mpr p).trans (beforeP (cut B) Mixed.labels u b nodes hg
    (pair_independent a h) (show 2 ≤ a+h+1 by omega) hl hu ht)

  have e := count_pairs B u j t
  have k := rest (j:=j) B u hu ht
  unfold first second
  constructor
  · exact e.trans_le (add_le_add_left q' _)
  · rw [e] at k
    exact (le_of_add_le_add_left (by rwa [← add_assoc] : (finrank (K a h) ↥(imA B u j t ⊔ imB B u j t) : ℤ) + D u (pairs B j) t ≤
      _ + ((finrank (K a h) ↥(imA B u j t ⊓ imB B u j t) : ℤ) + total B u (j+1) t))).trans
        (add_le_add_left p' _)

end
end Harborth.OddPairs

namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Finset Module Harborth.Lists.Positive.Filtration
noncomputable section
variable {a h n i t j : ℕ} (B : B1 a h n) (b : Fin n) (u : Fin n → K a h)
set_option maxHeartbeats 1000000

theorem movePos [Infinite (K a h)] (ha : 1 ≤ a) (hh : 1 ≤ h) (hu : Function.Injective u)
    (hg : ∀ i, u i ∈ ground Mixed.labels) (ht : t < n) (j : ℕ) :
    total B u j (t+1) ≤ fee B j + first B b u (t+1) + second B b u t + total B u (j+1) t := by
  have nn : 0 ≤ second B b u t := Int.natCast_nonneg _
  rcases lt_trichotomy j (min a h) with l|l|l
  · have p := (boundsPos B b u ha hh hu hg l.le (show t+1 ≤ n from ht)).1
    have q := (boundsPos B b u ha hh hu hg l.le ht.le).2
    have r : D u (pairs B j) (t+1) ≤ s B j + D u (pairs B j) t :=
      EvenGrid.eval_step hu _ _ (fun c => le_iSup (pairs B j) c) ht
    rw [fee,if_pos l]
    omega
  · have p := (boundsPos B b u ha hh hu hg l.le (show t+1 ≤ n from ht)).1
    have q := end_pairs B u hu (show t+1 ≤ n from ht) l
    rw [fee,if_neg (by omega),total_zero (j:=j+1) B u (by omega)]
    omega
  · have np : 0 ≤ first B b u (t+1) := Int.natCast_nonneg _
    rw [fee,if_neg (by omega),total_zero B u l,total_zero B u (by omega)]
    omega

end
end Harborth.OddPairs

namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Finset Module Harborth.Lists.Positive.Filtration
noncomputable section
variable {a h d : ℕ} (B : B1 a h (2*d)) (b : Fin (2*d)) (u : Fin (2*d) → K a h)
set_option maxHeartbeats 1000000

theorem pathPos [Infinite (K a h)] (ha : 1 ≤ a) (hh : 1 ≤ h) (hu : Function.Injective u)
    (hg : ∀ i, u i ∈ ground Mixed.labels) :
    total B u 0 d ≤ (∑ j ∈ range d, fee B j) +
      (∑ j ∈ range d, EvenGrid.cost (2*d)
        (w (D u (EvenGrid.graphs ((cut B).cells.block Mixed.labels b)))) j) - second B b u d := by
  let p (j : ℕ) := total B u j (d-j) + second B b u (d-j)
  have step (j : ℕ) (hj : j ∈ range d) : p j - p (j+1) ≤ fee B j + EvenGrid.cost (2*d)
      (w (D u (EvenGrid.graphs ((cut B).cells.block Mixed.labels b)))) j := by
    rw [mem_range] at hj
    have m := movePos B b u ha hh hu hg (t:=d-(j+1)) (by omega) j
    rw [show d-(j+1)+1=d-j by omega] at m
    rw [EvenGrid.list_cost u _ hu (by omega),show 2*d/2=d by omega]
    change _ ≤ fee B j + (second B b u (d-j) + first B b u (d-j))
    unfold p
    omega
  have h := sum_le_sum step
  rw [sum_range_sub',sum_add_distrib] at h
  have pz : p d = 0 := by simp only [p,tsub_self,total,second,D_zero,add_zero]
  rw [pz,sub_zero] at h
  exact (le_sub_iff_add_le).mpr h

end
end Harborth.OddPairs

namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Finset Module Harborth.Lists.Positive.Filtration
open Harborth.Straight Harborth.Formula
open Harborth.Common (F)
noncomputable section
variable {a h d n : ℕ}
set_option maxHeartbeats 1200000

theorem list_sumPos [Infinite (K a h)] (B : B1 a h (2*d)) (b : Fin (2*d)) (u : Fin (2*d) → K a h)
    (ha : 1 ≤ a+h) (hu : Function.Injective u) :
    (∑ j ∈ range d, EvenGrid.cost (2*d)
      (w (D u (EvenGrid.graphs ((cut B).cells.block Mixed.labels b)))) j) - second B b u d ≤
      (cut B).count - (z (2*OddGrid.k a h) : ℤ)*z (2*d) := by
  let M := (cut B).cells.block Mixed.labels b
  let m := w (D u (EvenGrid.graphs M))
  have ht := (pair_independent a h).comp Sum.inr Sum.inr_injective
  have e := ((cut B).estimate Mixed.labels u (by unfold OddGrid.k; omega) ht hu b).2
  rw [Fintype.card_fin] at e
  change Common.BipTable.eightVariance (2*d) m ≤ _ at e
  have eq := EvenGrid.cost_sum (2*d) m
  rw [Common.Parity.eps_two,show 2*d/2=d by omega] at eq
  have mid := EvenGrid.list_cost u M hu (t:=0) (by omega)
  rw [show 2*d/2=d by omega,Nat.sub_zero,EvenGrid.dual_dim u M hu (by omega),
    show 2*d-d=d by omega] at mid
  change EvenGrid.cost (2*d) m 0 = _ at mid
  push_cast at mid
  change (∑ j ∈ range d, EvenGrid.cost (2*d) m j) - D u (EvenGrid.graphs M) d ≤ _
  linarith only [mid,eq,e]

theorem reductionPos (B : B1 a h (2*d)) (ha : 1 ≤ a) (hh : 1 ≤ h) (hd : 1 ≤ d) :
    excess B - (∑ j ∈ range (min a h), s B j) ≤ OddGrid.gap B := by
  obtain ⟨u,hu,hg⟩ := outer_nodes (a:=a) (d:=h) (2*d) (by omega)
  let b : Fin (2*d) := ⟨0,by omega⟩
  let : Infinite (K a h) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (T a h ⊕ T a h) F) (K a h))
  have h₁ := initial (RingHom.id _) B u hu b
  change tau a h (2*d) ≤ EvenGrid.mix B (ix a h) + total B u 0 d at h₁
  have h₂ := pathPos B b u ha hh hu hg
  have h₃ := list_sumPos B b u (by omega) hu
  have h₄ : (∑ j ∈ range d, fee B j) ≤ ∑ j ∈ range (min a h), s B j := by
    unfold fee
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun j hj => mem_range.mpr (mem_filter.mp hj).2
    · exact fun _ _ _ => Int.natCast_nonneg _
  rw [OddGrid.gap,full_count,split_H]
  unfold excess
  linarith only [h₁,h₂,h₃,h₄]

end
end Harborth.OddPairs

namespace Harborth
open Formula Chains.Pencil
open Common (F)

theorem two_odd_even_B1Pos {a h d : ℕ} (ha : 1 ≤ a) (hh : 1 ≤ h) (hd : 1 ≤ d)
    (B : Strip.B1 F (2 * a + 1) (2 * h + 1) (2 * d)) :
    H (2 * a + 1) (2 * h + 1) (2 * d) ≤ OddGrid.fullCount B := by
  let v : Fin (2 * d) := ⟨0, by omega⟩
  have p : (∑ j ∈ Finset.range (min a h), OddPairs.s B j) ≤ OddPairs.cost B v :=
    Finset.sum_le_sum fun j hj => OddPairs.pairBoundPos ha hh B v j (Finset.mem_range.mp hj)
  obtain ⟨f⟩ := OddPairs.familiesPos ha hh (OddGrid.hub v B)
  have q := OddPairs.family_boundPos ha hh f
  rw [OddPairs.cost_hub] at q
  change OddPairs.cost B v ≤ OddGrid.excess B at q
  have r := OddPairs.reductionPos B ha hh hd
  unfold OddGrid.gap OddGrid.total at r
  omega

theorem three_odd_B1Pos {a h d : ℕ} (ha : 1 ≤ a) (hh : 1 ≤ h)
    (B : Strip.B1 F (2 * a + 1) (2 * h + 1) (2 * d + 1)) :
    H (2 * a + 1) (2 * h + 1) (2 * d + 1) ≤ OddGrid.fullCount B := by
  obtain ⟨w, hw, hg⟩ := OddGrid.Mixed.outer_nodes (a := a) (d := h) (2 * d + 1) (by omega)
  let b : OddGrid.O d := ⟨0, by omega⟩
  let : Infinite (OddGrid.K a h) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (OddGrid.T a h ⊕ OddGrid.T a h) F)
      (OddGrid.K a h))
  have ht : AlgebraicIndependent F (OddGrid.Mixed.labels (a := a) (d := h)) :=
    (OddGrid.Mixed.pair_independent a h).comp Sum.inr Sum.inr_injective
  have hsteps := OddGrid.Mixed.steps (RingHom.id _) B b
    OddGrid.Mixed.labels w hw
    (OddGrid.Mixed.diagonalPos B b w ha hh hw hg)
  have hstage : OddGrid.Stage B b OddGrid.Mixed.labels w := by
    by_cases hd : 0 < d
    · exact OddGrid.stage B b OddGrid.Mixed.labels w (RingHom.id _) _ _ hd hw hsteps
    · have hd0 : d = 0 := by omega
      subst hd0
      refine ⟨fun _ => 0, ?_, fun s hs => by omega, fun s hs => by omega⟩
      have htop := hsteps.top 0 (Nat.zero_le _)
      have hev := hsteps.evalB 0 (Nat.zero_le _) 0 le_rfl
      rw [OddGrid.dim_upB] at hev
      have hinit := hsteps.initial
      unfold OddGrid.b0
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      omega
  exact OddGrid.table_boundPos B b OddGrid.Mixed.labels w ha hh ht hw hstage

end Harborth
