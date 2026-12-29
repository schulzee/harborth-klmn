import ThreeOdd47Join
import ThreeOdd47PBound

namespace Harborth.ThreeOdd47.Mixed
open Harborth.Even47 (A F)
open Harborth.TwoEven47.TraceSystem
open Finset Polynomial Harborth.EvenStage.Positive.Filtration Module
noncomputable section
variable {a d n t j : ℕ} (B : B1 a d n) (b : Fin n) (y : Fin n → K a d)

theorem pair_independent (a d : ℕ) :
    AlgebraicIndependent F (Sum.elim (nodes (a:=a) (d:=d)) labels) := by
  have h := (independent a d).comp (Sum.map (ix a d) (ix a d))
    ((Equiv.sumCongr (ix a d) (ix a d)).injective)
  convert h using 1
  funext i
  cases i <;> rfl

theorem outer_nodes (n : ℕ) (hk : 2 ≤ a+d+1) :
    ∃ y : Fin n → K a d, Function.Injective y ∧ ∀ i, y i ∈ ground labels := by
  let r : A (a+d+1) := ⟨0,by omega⟩
  let v := labels (a:=a) (d:=d) r
  have hv : Transcendental F v := (pair_independent a d).transcendental (.inr r)
  refine ⟨fun i => v^i.val,?_,fun i => (ground labels).toSubfield.pow_mem (label_mem _ r) _⟩
  intro i j h
  have eq : (X : F[X])^i.val = X^j.val := by
    apply (transcendental_iff_injective.mp hv)
    simpa using h
  apply Fin.ext
  simpa using congrArg natDegree eq

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem diagonal {v : ℕ} (B : B1 a d (2*v+1)) (b : O v) (w : O v → K a d)
    (ha : 2 ≤ a) (hd : 2 ≤ d) (hw : Function.Injective w) (hg : ∀ i, w i ∈ ground labels) :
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

theorem list_bound : ListEstimate := by
  intro a d v ha hd hv B
  obtain ⟨w,hw,hg⟩ := outer_nodes (a:=a) (d:=d) (2*v+1) (by omega)
  let b : O v := ⟨0,by omega⟩
  let : Infinite (K a d) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (T a d ⊕ T a d) F) (K a d))
  refine ⟨K a d,inferInstance,inferInstance,inferInstance,inferInstance,b,labels,w,
    (pair_independent a d).comp Sum.inr Sum.inr_injective,hw,?_⟩
  exact stage B b labels w (RingHom.id _) _ _ (by omega) hw
    (steps (RingHom.id _) B b labels w hw (diagonal B b w ha hd hw hg))

#print axioms diagonal
#print axioms list_bound
end
end Harborth.ThreeOdd47.Mixed
