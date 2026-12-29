import EightAgreementClose
import EightRootCompare

/-! §9, agreement away from at most five targets. Six column moments
encode the affine quotient. The stacked local lemma applies to every
exceptional row when the heavy kernel line interpolates across all rows. -/
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

variable [CharP K 2] [Infinite K] [Algebra (ZMod 2) K]
  (D : Data K (2*m+1) 8) (M : Row m → Mask) (P : Poly K m)
  (hm : 4 ≤ m) (le : m ≤ 5) (F : Subfield K) (hu : ∀ i, D.u i ∈ F)
  (hs : AlgebraicIndependent F D.x) (ind : AlgebraicIndependent (ZMod 2) D.u)
  (hp : P ≠ 0) (em : emom D M P)
include hm le hu hs ind hp em

theorem agreement : Agreement D M P := by
  apply agree_of_comparison D M P hm le F hu hs ind hp em (fun _ => zero_gauge ind)
  intro M N ne rg ker nz
  obtain ⟨j,h,g,_⟩ := common_target D.u ind M N ne rg ker nz
  exact ⟨j,h,g⟩

#print axioms agreement
end
end Harborth.EvenStage.Eight
