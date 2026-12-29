import TwoEven47BridgeCenter
import TwoEven47DescentDiag
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

variable {C X Y : Poly a b}
theorem build_input (ha : 2 ≤ a) (hb : 2 ≤ b)
    (A : Row G (gapA a b) (capA a b) U X) (B : Row G (gapB a b) (capB a b) V Y)
    (mid : CentralPiece G C) (eq : D = C + (X + rev Y))
    (gone : Vanish G D) (di : ∀ i p, tab D i p i p = 0) (test : M G (wz * D * Y) = 0) :
    Input G D U V X Y := by
  have bnd : D ∈ span a b (capA a b) := by
    rw [eq]
    exact Submodule.add_mem _ mid.2.1 (Submodule.add_mem _ A.caps
      (span_rev B.caps (by unfold capA capB; intros;omega)))
  refine ⟨A,B,?_,bnd,gone,diag_of_grid ha hb (span_mono (by unfold capA;intros;omega) bnd) di,
    ?_,?_,test⟩
  · rw [show D + (U.r 0 + rev (V.r 0)) = C + (U.r 0 + X) + rev (V.r 0 + Y) by
          rw [eq];simp only [rev,map_add];ac_rfl]
    unfold central
    exact Submodule.add_mem _ (Submodule.add_mem _ mid.1
      (span_mono (by unfold gapA;intros;omega) A.diff))
      (span_rev B.diff (by unfold gapB;intros;omega))
  · rw [show D + U.r 0 = C + ((U.r 0 + X) + rev Y) by rw [eq];ac_rfl]
    exact Submodule.add_mem _ mid.2.2 (Submodule.mem_sup_left (Submodule.add_mem _
      (span_mono (by unfold gapA;intros;omega) A.diff)
      (span_rev B.source (by intros;omega))))
  · have radd (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add _ _ _
    rw [show rev D + V.r 0 = rev C + rev X + (V.r 0 + Y) by
          rw [eq,radd,radd,rev_rev];ac_rfl]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (span_rev mid.1 (by intros;omega)) (span_rev A.source (by intros;omega)))
      (span_mono (by unfold gapB;intros;omega) B.diff)

theorem swap_row {R P S Q : Pred} (h : Row G R P U X)
    (r : ∀ x y s t, R x y s t → S y x t s)
    (p : ∀ x y s t, P x y s t → Q y x t s) :
    Row (dual G) S Q (swapT U) (swap X) := by
  refine ⟨h.reg.swap,fun i hi => span_swap (h.edge i hi) (by unfold rim;intros;omega),?_,
    span_swap h.caps p,span_swap h.bound p,span_swap h.source (by intros;omega)⟩
  change swap (U.r 0) + swap X ∈ _
  rw [← map_add]
  exact span_swap h.diff r

#print axioms build_input

end
end Harborth.TwoEven47.Inject
