import PoleCoefficientsInjective
import SevenTrace

namespace Harborth.EvenStage.Data
open Harborth.PoleCoefficients
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m n : ℕ}

def ColumnTrace (D : Data K (2*m+1) (2*n)) (adj : Adjacency D.matrix) (J : Func K) : Prop :=
  ∀ Q : Fin (2*n) → K → K → K,
    (∀ i x y, J (D.u i) x (D.u i) y = (x-y)*Q i x y) →
    ∀ p q k l : ℕ, p ≤ n → q < n → k ≤ m → l < m →
    Z (columnTour D adj) D.u D.x Q k l (p+q) =
      D.quad D.lift (fun u s v y => J u s v y * u^p * v^q * (s^k * y^l + s^l * y^k))
end
end Harborth.EvenStage.Data
