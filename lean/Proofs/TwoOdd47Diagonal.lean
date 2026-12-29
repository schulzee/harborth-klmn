import TwoOdd47Join
import TwoOdd47Count

/-! R98 Lemma 4.4. Charge the two diagonals separately. -/
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed
open Harborth.TwoEven47.TraceSystem
open Harborth.TwoEven47 (atNodes drop_ker graphs dualGraphs)
open Finset Module Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a h n i t j : ℕ} (B : B1 a h n) (b : Fin n) (u : Fin n → K a h)
set_option maxHeartbeats 1000000
theorem rest (hu : Function.Injective u) (hi : i ≤ n) :
    total B u j i ≤
      (finrank (K a h) ↥(imA B u j i ⊔ imB B u j i):ℤ) +
      finrank (K a h) ↥(imA B u j i ⊓ imB B u j i) +
      (total B u (j+1) i) := by
  have ia : Function.Injective (shift (K a h) (a+1) h (a+h+1) j) := shift_inj (RingHom.id (K a h)) (by omega) (by omega)
  have ib : Function.Injective (shift (K a h) a (h+1) (a+h+1) j) := shift_inj (RingHom.id (K a h)) (by omega) (by omega)
  have a₁ := drop_ker hu hi (localA (RingHom.id _) B j) (localA (RingHom.id _) B (j+1))
    _ (traceA (K a h) a h j) ia (division (by omega) ia) (fun _ _ z => shift_localA (RingHom.id _) z)
  have b₁ := drop_ker hu hi (localB (RingHom.id _) B j) (localB (RingHom.id _) B (j+1))
    _ (traceB (K a h) a h j) ib (division (by omega) ib) (fun _ _ z => shift_localB (RingHom.id _) z)
  have a₂ := ((atNodes u (traceA (K a h) a h j)).domRestrict (space u (localA (RingHom.id _) B j) i)).finrank_range_add_finrank_ker
  have b₂ := ((atNodes u (traceB (K a h) a h j)).domRestrict (space u (localB (RingHom.id _) B j) i)).finrank_range_add_finrank_ker
  have e := Submodule.finrank_sup_add_finrank_inf_eq (imA B u j i) (imB B u j i)
  unfold imA imB frontA frontB at e ⊢
  unfold total
  unfold D at a₁ b₁ ⊢
  zify at a₂ b₂ e
  linarith! only [a₂,b₂,e,a₁,b₁]


def first (t : ℕ) := D u (dualGraphs ((cut B).cells.block Mixed.labels b)) t
def second (t : ℕ) := D u (graphs ((cut B).cells.block Mixed.labels b)) t

set_option synthInstance.maxHeartbeats 100000 in
theorem bounds (ha : 2 ≤ a) (hh : 2 ≤ h) (hu : Function.Injective u)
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

#print axioms bounds
end
end Harborth.TwoOdd47
