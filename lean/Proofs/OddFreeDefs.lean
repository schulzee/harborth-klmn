import SevenTrace
import EvenStageNeighbour

/-! The free-star graph of the columns. The graph for rows uses D.transpose. -/
namespace Harborth.EvenStage.Data
variable {K : Type} [Field K] {m n : ℕ}

def FreeEdge (D : Data K m n) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ p q, p ≠ q → D.bit p i q j = false

def FreeConnected (D : Data K m n) : Prop :=
  ∀ i j, Relation.ReflTransGen D.FreeEdge i j

def FreeGauge (D : Data K m n) (S : Finset (Fin n)) : Prop :=
  ∀ i j, ∃ σ θ : Fin m → K, ∀ p q, p ≠ q →
    D.matrix p i q j = (if (i ∈ S ↔ j ∈ S) then D.matrix p i q i else 0) + σ p + θ q

end Harborth.EvenStage.Data
