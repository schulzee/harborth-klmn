import SpokeTensorBasis
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

variable (A : Coupled.MatrixU K a d h)
    (support : ∀ p q, A p q ≠ 0 → h ≤ p.k ∧ h ≤ q.k)
include support

theorem convert_grid {x y X Y : K} (nx : x ≠ 0) (nxy : x+y ≠ 0)
    (nX : X ≠ 0) (nXY : X+Y ≠ 0) :
    ev _ y Y (sample (convertTensor A) x X) =
    ∑ p, ∑ q, A p q * gg p x y * gg q X Y := by
  rw [convert_pol]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases e : A p q = 0
  · simp [e]
  rw [pol_gg p (support p q e).1 nx nxy,pol_gg q (support p q e).2 nX nXY]

variable [CharP K 2]

theorem convert_trace (r : K) {x Y : K} (nx : x ≠ 0) (nY : x+Y ≠ 0) :
    ev _ r Y (sample (convertTensor A) r x) =
    ∑ p, ∑ q, if p.k=h then A p q * r^p.j * gg q x Y else 0 := by
  rw [convert_pol]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases e : A p q = 0
  · simp [e]
  rw [pol_diag p (support p q e).1 r,pol_gg q (support p q e).2 nx nY]
  split <;> simp

theorem convert_both (strict : ∀ p q, A p q ≠ 0 → 2*h < p.k+q.k) (x X : K) :
    ev _ x X (sample (convertTensor A) x X) = 0 := by
  rw [convert_pol]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases e : A p q = 0
  · simp [e]
  have := strict p q e
  rw [pol_diag p (support p q e).1 x,pol_diag q (support p q e).2 X]
  split_ifs <;> first | omega | simp

#print axioms convert_grid
#print axioms convert_trace
#print axioms convert_both
end
end Harborth.BasePaper.Spoke.NoPole
