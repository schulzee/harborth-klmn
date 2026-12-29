import SplitAllFinite
import SplitAllBasis
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial Matrix Finset
noncomputable section
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
set_option maxHeartbeats 1800000

theorem minor (A : Matrix J I K) :
    ∃ (r : ℕ) (rows : Fin r → J) (cols : Fin r → I), Function.Injective rows ∧
      Function.Injective cols ∧ (A.submatrix rows cols).det ≠ 0 ∧
      ∃ Z : Matrix (Fin r) I K, A.submatrix id cols * Z = A := by
  classical
  obtain ⟨ι,c,ic,span,li⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective c ic
  let e := (Fintype.equivFin ι).symm
  let cols := c ∘ e
  let B := A.submatrix id cols
  have ib : Function.Injective B.mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    exact li.comp e e.injective
  have eq : LinearMap.range B.mulVecLin = LinearMap.range A.mulVecLin := by
    rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin,← span]
    have h : B.col = (A.col ∘ c) ∘ e := rfl
    rw [h,EquivLike.range_comp]
  have span' (i) : ∃ v, B *ᵥ v = A.col i := by
    change A.col i ∈ LinearMap.range B.mulVecLin
    rw [eq,Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨_,rfl⟩
  choose z hz using span'
  let Z := Matrix.of fun j i => z i j
  have bz : B * Z = A := by ext j i; exact congrFun (hz i) j
  obtain ⟨R,h⟩ := Select.left B ib
  obtain ⟨S,ir,is⟩ := Select.choose_cells R B (by rw [h];simp [Function.Injective])
  have lo := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (B.submatrix (Subtype.val : ↥S → J) id).mulVecLin from is)
  have hi := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (R.submatrix id (Subtype.val : ↥S → J)).mulVecLin from ir)
  have card : Fintype.card (Fin (Fintype.card ι)) = Fintype.card ↥S := by
    simpa only [Module.finrank_pi] using le_antisymm lo hi
  let u := Fintype.equivOfCardEq card
  let rows := (Subtype.val : ↥S → J) ∘ u
  refine ⟨_,rows,cols,Subtype.val_injective.comp u.injective,ic.comp e.injective,?_,Z,bz⟩
  have inj : Function.Injective (A.submatrix rows cols).mulVec := by
    intro x y eq
    apply is
    funext j
    obtain ⟨k,rfl⟩ := u.surjective j
    exact congrFun eq k
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero

#print axioms minor
end
end Harborth.SplitAll.Trace
