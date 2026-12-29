import TwoEven47BridgeInput
import TwoEven47StartId
import TwoEven47StartEdge
import TwoEven47DescentHalf

/-! R95 Lemma 10.2. The same two tails supply the start identities in both orientations. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V T : Tail a b}
set_option maxHeartbeats 700000

variable {X Y : Poly a b}

def sumSystem (U V : Tail a b) : Tail a b where
  e i := U.e i + V.e i
  r i := U.r i + V.r i
  recurs i := by rw [U.recurs i,V.recurs i,mul_add,add_add_add_comm]
  finite := by
    obtain ⟨n,hn⟩ := U.finite
    obtain ⟨m,hm⟩ := V.finite
    exact ⟨max n m,fun i h => by rw [hn i (by omega),hm i (by omega),add_zero]⟩

theorem regular_sumSystem (hu : Regular G U) (hv : Regular G V) : Regular G (sumSystem U V) := by
  refine ⟨fun i => Submodule.add_mem _ (hu.size i) (hv.size i),?_⟩
  intro i E he
  simp only [sumSystem,mul_add,add_mul,map_add,hu.van i E he,hv.van i E he,add_zero]

theorem vanish_sum_rev (hv : Vanish G D) : Vanish G (D + rev D) := by
  intro i p q r hp hi e
  rw [map_add,tab_rev]
  change tab D i p q r + tab D q r i p = 0
  rw [hv i p q r hp hi e,zero_add]
  apply hv q r i p hp.symm hi.symm
  rw [← e]
  exact G.separate _ _ (by simp [Even47.ends,hp,hi])

theorem sumSystem_cen (hc : D + (U.r 0 + rev (V.r 0)) ∈ central a b) :
    center (sumSystem U V) (D + rev D) ∈ central a b := by
  have hr : rev (D + (U.r 0 + rev (V.r 0))) ∈ central a b :=
    span_rev hc (by intros;omega)
  have lin (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add (rename flip) _ _
  have h := Submodule.add_mem _ hc hr
  simp only [lin,rev_rev] at h
  simp only [center,sumSystem,lin]
  exact (show D + rev D + (U.r 0 + V.r 0 + (rev (U.r 0) + rev (V.r 0))) =
    D + (U.r 0 + rev (V.r 0)) + (rev D + (rev (U.r 0) + V.r 0)) by ac_rfl).symm ▸ h

theorem Input.sum_start (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Input G D U V X Y)
    (ht : T.r 0 = U.r 0 + V.r 0) : Start G T (D + rev D) :=
  start_id ha hb (span_mono (by unfold capA;intros;omega) h.bounds)
    h.gone h.alt h.right.reg ht (edge_left h.edge) (edge_right G h.other)

theorem sum_prepared (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Both G D U V X Y) :
    Prepared G (D + rev D) := by
  have core : Core G (sumSystem U V) (D + rev D) :=
    ⟨regular_sumSystem h.1.left.reg h.1.right.reg,sumSystem_cen h.1.cen,rev_twice D,
      vanish_sum_rev h.1.gone⟩
  have alt : diag (D + rev D) = 0 := by
    rw [diag,map_add,← diag,← diag,diag_rev,CharTwo.add_self_eq_zero]
  refine ⟨sumSystem U V,sumSystem U V,⟨core,alt,h.1.sum_start ha hb rfl⟩,
    ⟨core.swap,?_,?_⟩,fun _ _ => rfl⟩
  · rw [← swap_diag,alt,map_zero]
  · have eq : swap (D + rev D) = swap (rev D) + rev (swap (rev D)) := by
      rw [map_add,← swap_rev (rev D),rev_rev,add_comm]
    rw [eq]
    apply h.2.sum_start hb ha
    change swap (U.r 0 + V.r 0) = swap (V.r 0) + swap (U.r 0)
    rw [map_add,add_comm]

#print axioms sum_prepared

end
end Harborth.TwoEven47.Inject
