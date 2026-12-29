import EightDefs
import EightLocalDefs
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

def Agreement (D : Data K (2*m+1) 8) (M : Fin (2*m+1) → Mask) (P : Poly K m) :=
  ∃ T : Finset Ix, T.card ≤ 5 ∧ ∃ (d : Ix → Ix → Bool) (c : Ix → Fin (2*m+1) → Bool)
    (b : Fin (2*m+1) → Ix → Bool), ∀ a i j, i ≠ j → j ∉ T →
      value P (D.u i) (D.x a) ≠ 0 → M a i j = (d i j ^^ c i a ^^ b a j)
end
end Harborth.EvenStage.Eight
