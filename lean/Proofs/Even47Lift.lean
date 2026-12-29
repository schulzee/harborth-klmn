import Even47System
import Even47Residual

namespace Harborth.Even47.Limits
open Harborth.SplitAll Harborth.EvenStage.OrderOne.Shift Module LinearMap Harborth.Even47.Cube Polynomial
noncomputable section
variable {a d : ℕ}

theorem lift_limit (D : B1 a d) (j : ℕ) {v} (hv : v ∈ limitSpace D j) :
    ∃ f : Box a d j → Fr (K a d), ∃ p : Coeff (K a d)[X] (U a d j) a d,
      f ∈ ker ((allRows D j).map (Even47.extend a d)).mulVecLin ∧
      ∀ i b, inc (p (i,b)) = inc (X : (K a d)[X]) ^ min b.val (a-1) * f (i.1,i.2,b) ∧
        (p (i,b)).coeff 0 = v (i,b) := by
  obtain ⟨p,⟨f,hf,h⟩,hp⟩ := hv
  refine ⟨fun i => f (reshape a d j i), p, mem_ker.mpr ?_, fun i b =>
    ⟨(congrFun h (i,b)).symm,hp _⟩⟩
  funext r
  have e := congrFun (mem_ker.mp hf) r
  exact ((reshape a d j).sum_comp (fun i =>
    (system D j).map (Even47.extend a d) r i * f i)).trans e

theorem stack_map {I J L k k' : Type} [Field k] [Field k'] [Fintype I]
    (φ : k →+* k') (M : Matrix J I k) (N : Matrix L I k) :
    ker ((stack M N).map φ).mulVecLin =
      ker (M.map φ).mulVecLin ⊓ ker (N.map φ).mulVecLin := by
  have h : (stack M N).map φ = stack (M.map φ) (N.map φ) := by
    ext i l
    cases i <;> rfl
  rw [h,ker_stack]

#print axioms lift_limit
end
end Harborth.Even47.Limits
