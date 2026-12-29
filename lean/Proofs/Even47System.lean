import Even47Cube
import Even47Normalize

namespace Harborth.Even47.Limits
open Harborth.SplitAll Harborth.EvenStage.OrderOne.Shift Module LinearMap Harborth.Even47.Cube
noncomputable section
variable {a d j : ℕ} {k I J L : Type} [Field k] [Fintype I]

def stack (M : Matrix J I k) (N : Matrix L I k) : Matrix (J ⊕ L) I k :=
  Matrix.of (Sum.elim M N)

theorem ker_stack (M : Matrix J I k) (N : Matrix L I k) :
    ker (stack M N).mulVecLin = ker M.mulVecLin ⊓ ker N.mulVecLin := by
  ext f
  simp only [Submodule.mem_inf,mem_ker,funext_iff,Sum.forall,Pi.zero_apply]
  rfl

abbrev Rows (a d j : ℕ) := ((((A a × Fin (d-j)) ⊕ (A d × Fin (a-j))) ⊕ Tests a d j) ⊕
  (U a d j × Fin (P a d))) ⊕ (Test a d j × Fin (P a d))

def allRows (D : B1 a d) (j : ℕ) : Matrix (Rows a d j) (Box a d j) (K a d) :=
  stack (stack (stack (stack (zeroA a d j) (zeroB a d j)) (moments D j))
    (LinearMap.toMatrix' (high a d j))) (extra D j)

theorem common_ker (D : B1 a d) (j : ℕ) :
    ker (allRows D j).mulVecLin = common D j := by
  simp only [allRows,ker_stack,Cube.common]
  have h : (LinearMap.toMatrix' (high a d j)).mulVecLin = high a d j := by
    exact Matrix.toLin'_toMatrix' _
  rw [h]

def reshape (a d j : ℕ) : Box a d j ≃ U a d j × Fin (a+d) :=
  (Equiv.prodAssoc _ _ _).symm

def system (D : B1 a d) (j : ℕ) :=
  (allRows D j).submatrix _root_.id (reshape a d j).symm

theorem change (D : B1 a d) (j : ℕ) :
    finrank (K a d) (ker (system D j).mulVecLin) = finrank (K a d) (common D j) := by
  let e := LinearEquiv.funCongrLeft (K a d) (K a d) (reshape a d j).symm
  have h : (system D j).mulVecLin.comp e.toLinearMap = (allRows D j).mulVecLin := by
    apply LinearMap.ext
    intro f
    funext r
    exact (reshape a d j).symm.sum_comp (fun i => allRows D j r i * f i)
  rw [← common_ker,← h,ker_comp]
  rw [(Submodule.equivMapOfInjective e.toLinearMap e.injective ((ker (system D j).mulVecLin).comap e.toLinearMap)).finrank_eq,
    Submodule.map_comap_eq_of_surjective (f:=e.toLinearMap) e.surjective]

def limitSpace (D : B1 a d) (j : ℕ) := Trace.red (normalized (system D j))

theorem common_dimension (D : B1 a d) (j : ℕ) :
    let S := limitSpace D j
    finrank (K a d) (S.map left) +
    finrank (K a d) ((S ⊓ ker left : Submodule (K a d)
      (Coeff (K a d) (U a d j) a d)).map right) = finrank (K a d) (common D j) :=
  (dimension (system D j)).trans (change D j)

#print axioms common_dimension
end
end Harborth.Even47.Limits
