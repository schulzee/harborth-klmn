import CountSpaceIntersection
import CountBarrierFiltration

namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α] [Fintype ι]
variable [Infinite K] (y : ι → K) (U : ι → Submodule K (α → K))

theorem weight_nonneg (e : ℕ) : 0 ≤ w (D y U) e := by
  cases e with
  | zero => rw [w,k,D_zero,sub_zero]; unfold D; positivity
  | succ e =>
    rw [w]
    exact sub_nonneg.mpr (gain_mono y U (Nat.le_succ e))

theorem D_bound (hy : Function.Injective y) (W : ι → Submodule K (α → K))
    (disj : ∀ i, Disjoint (U i) (W i)) {H h : ℕ} {r x : ℤ}
    (card : Fintype.card ι = 2*H) (dim : (Fintype.card α : ℤ) = 2*r) (hr : 0 < r)
    (same : ∀ i, (finrank K (U i) : ℤ) = r) (hh : h ≤ H)
    (cells : (2*(H:ℤ))^2*r -
      (∑ i, ∑ j, (finrank K (U j ⊓ W i : Submodule K (α → K)) : ℤ)) - 2*H*r ≤ 2*x) :
    let Δ := x-(H:ℤ)*(H-1)*r
    let δ := (H:ℤ)-h
    0 ≤ Δ ∧ D y U h ^ 2 + 2*δ*r*D y U h ≤ r*Δ ∧ (2*δ+1)*D y U h ≤ Δ := by
  have top : k (D y U) (Fintype.card ι) = 2*r := (gain_top y U).trans dim
  have endval : D y U (Fintype.card ι) = 2*H*r := by
    unfold D
    rw [space_dim hy U,Nat.cast_sum]
    simp only [same,sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  have cmp := intersection y U hy W disj
  have nc : (Fintype.card ι : ℤ) = 2*H := by exact_mod_cast card
  simp only [nc] at cmp
  refine CountBarrier.filtration_bound (range (Fintype.card ι+1)) (fun e => (e:ℤ)) (w (D y U))
    hr (by omega) (fun e _ => weight_nonneg y U e) ((sum_w _ _).trans top) ?_ cmp cells
    (by unfold D; positivity) ?_
  · rw [sum_ew _ (D_zero y U),top,endval,nc]
    ring
  · rw [reconstruct_D _ (D_zero y U) (show h ≤ Fintype.card ι by omega)]
    apply sum_le_sum
    intro i _
    rw [show (H:ℤ)-i-(H-h) = h-i by ring]

#print axioms D_bound
end
end Harborth.EvenStage.Positive.Filtration

