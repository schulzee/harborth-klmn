import TwoEven47Join
import ThreeOdd47PBound

namespace Harborth.TwoEven47
open Even47 Finset Polynomial Harborth.EvenStage.Positive.Filtration TraceSystem Module
open Harborth.MainConjecture Harborth.TripArc
noncomputable section
variable {a d n t j : ℕ} (B : Table a d n) (b : Fin n) (y : Fin n → K a d)

theorem pair_independent (a d : ℕ) :
    AlgebraicIndependent F (Sum.elim (nodes (a:=a) (d:=d)) labels) := by
  have h := (independent_nodes a d).comp (Sum.map (index a d) (index a d))
    ((Equiv.sumCongr (index a d) (index a d)).injective)
  convert h using 1
  funext i
  cases i <;> rfl

theorem outer_nodes (n : ℕ) (hk : 2 ≤ a+d) :
    ∃ y : Fin n → K a d, Function.Injective y ∧ ∀ i, y i ∈ ground labels := by
  let r : A (a+d) := ⟨0,by omega⟩
  let v := labels (a:=a) (d:=d) r
  have hv : Transcendental F v := (pair_independent a d).transcendental (.inr r)
  refine ⟨fun i => v^i.val,?_,fun i => (ground labels).toSubfield.pow_mem (label_mem _ r) _⟩
  intro i j h
  have eq : (X : F[X])^i.val = X^j.val := by
    apply (transcendental_iff_injective.mp hv)
    simpa using h
  apply Fin.ext
  simpa using congrArg natDegree eq

theorem past (B₀ : Fin n → Submodule (K a d) (Box a d j → K a d))
    (hj : min a d ≤ j) : D y B₀ t = 0 := by
  have u : Subsingleton (space y B₀ t) := by
    refine ⟨fun p q => Subtype.ext (funext fun i => ?_)⟩
    have hx := i.1.isLt
    have hy := i.2.1.isLt
    omega
  unfold D
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem diagonal (hk : 2 ≤ a+d) (hy : Function.Injective y) (hg : ∀ i, y i ∈ ground labels)
    (ht : t ≤ n) :
    dimA B y j t + dimB B y j t ≤
      D y (graphs ((block B).cells.block labels b)) t +
      D y (dualGraphs ((block B).cells.block labels b)) t +
      (dimA B y (j+1) t + dimB B y (j+1) t) := by
  by_cases hj : j < min a d
  · have hl : Function.Injective (labels (a:=a) (d:=d)) := lz.comp (index a d).injective
    let : Module.Finite (K a d) (Qtarget B b y t) := by unfold Qtarget Qspace; infer_instance
    let : Module.Finite (K a d) (Ptarget B b y t) := by unfold Ptarget Pspace; infer_instance
    have q := (Submodule.finrank_mono (sup_Q (j:=j) B b y hk hy ht)).trans
      (Submodule.finrank_map_le _ _)
    have p := (Submodule.finrank_mono (inf_P (j:=j) B b y hk hy ht)).trans
      (Submodule.finrank_map_le _ _)
    have q' := (Int.ofNat_le.mpr q).trans (beforeQ (block B) labels y b nodes hg
      (pair_independent a d) hk hl hy ht)
    have p' := (Int.ofNat_le.mpr p).trans (beforeP (block B) labels y b nodes hg
      (pair_independent a d) hk hl hy ht)
    refine (rest B y hy ht hj).trans ?_
    rw [add_comm (D y (graphs _ ) _)]
    exact add_le_add_left (add_le_add q' p') _
  · unfold dimA dimB
    rw [past y _ (le_of_not_gt hj),past y _ (le_of_not_gt hj),
      past y (localA B (j+1)) (by omega),past y (localB B (j+1)) (by omega)]
    unfold D
    simp only [add_zero]
    positivity

theorem cut_inputs : CutInputs := by
  intro a d n ha hd B b
  obtain ⟨y,hy,hg⟩ := outer_nodes n (show 2 ≤ a+d by omega)
  exact ⟨y,hy,fun _ _ _ ht => diagonal B b y (by omega) hy hg ht.le⟩

theorem grid_bridge : Parity.GridBridge := bridge cut_inputs

theorem two_even (g : ExactGrid) (ha : 0 < a) (hd : 0 < d) (hn : 0 < n) :
    cr (2*a) (2*d) n = H (2*a) (2*d) n := exact_cr cut_inputs g ha hd hn

#print axioms diagonal
#print axioms cut_inputs
#print axioms grid_bridge
#print axioms two_even
end
end Harborth.TwoEven47
