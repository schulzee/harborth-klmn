import EvenStageStart

/-! K567 §5, row version of the ordered trace test. -/
namespace Harborth.EvenStage.Data
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d m n : ℕ}

def RowTrace (D : Data K (2*a+1) (2*d)) (adj : Adjacency D.matrix) (J : Func K) : Prop :=
  ∀ Q : Fin (2*a+1) → K → K → K,
    (∀ b x y, J x (D.x b) y (D.x b) = (x-y)*Q b x y) →
    ∀ p q k l : ℕ, p ≤ d → q < d → k ≤ a → l ≤ a →
    Z (D.tournaments adj) D.x D.u Q p q (k+l) =
      D.quad D.lift (fun u s v y => J u s v y * s^k * y^l * (u^p * v^q + u^q * v^p))

def JointIndependent (D : Data K m n) : Prop :=
  ∀ (v : Fin m → K) (w : Fin n → K), ∃ δ : Velocity K,
    (∀ i, δ (D.x i) = v i) ∧ ∀ j, δ (D.u j) = w j

def traceEdges (D : Data K m n) (J : Func K) : EdgeArray K m n :=
  fun i j b c => D.lift i b j c * J (D.u b) (D.x i) (D.u c) (D.x j)
def traceRows (D : Data K m n) (J : Func K) : RowArray K m n :=
  fun i b c => D.matrix i b i c * J (D.u b) (D.x i) (D.u c) (D.x i)
end
end Harborth.EvenStage.Data
