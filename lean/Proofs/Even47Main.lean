import Even47Both
import Even47MixedTests

namespace Harborth.Even47
open Ordered
/-- Precisely the remaining inputs used by the assembled proof. -/
def LargeGrids (P : ∀ {a d}, B1 a d → Prop) : Prop :=
  ∀ {a d : ℕ}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d,
    10 + 2*Cube.P a d < min a d → P D

def Injectivity : Prop := LargeGrids (fun D => Function.Injective (evaluation D))

def Orthogonality : Prop := LargeGrids (fun D => ∀ f g : Domain D,
  onBoth D (fun z => value D z f * value D z.swap g) = 0)

theorem grid_of_evaluation (inj : Injectivity) (iso : Orthogonality) : OneGrid := by
  apply grid_of_ordered
  intro a d ha hd D hl
  apply dimension_bound D (inj ha hd D hl)
  intro f g
  rw [eval_pair]
  exact iso ha hd D hl f g

theorem conclusions (inj : Injectivity) (iso : Orthogonality)
    (g : Parity.GridBridge) (r : Copy.PolygonalRouting) :
    OneGrid ∧ Parity.T1 ∧ Parity.T2 :=
  let grid : OneGrid := grid_of_evaluation inj iso
  ⟨grid,Parity.both_theorems (Copy.localCopy_of_polygonal r) g grid⟩

#print axioms grid_of_evaluation
#print axioms conclusions
end Harborth.Even47
