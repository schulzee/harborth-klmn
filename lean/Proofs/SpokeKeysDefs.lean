import SpokeNoPoleWitness
import EvenStageDelete
import SpokeBalance
import SpokeDeltaReduce
namespace Harborth.BasePaper.Spoke.Keys
open Harborth.ParallelSmallOdd Harborth.EvenStage Harborth.Paper1
open Harborth.BasePaper.Pencil Harborth.BasePaper.Spoke.NoPole Coupled Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}

def gridVal (U : MatrixU K a d h) (x s v y : K) :=
  ∑ p, ∑ q, U p q * gg p x s * gg q v y

def test (E : EvenStage.Data K m n) (V : K → K → K → K → K) (r t k l : ℕ) :=
  ∑ p, ∑ i, ∑ q, ∑ j, E.lift p i q j * mon E.x E.u r k p i * mon E.x E.u t l q j *
    V (E.u i) (E.x p) (E.u j) (E.x q)

def Tests (E : EvenStage.Data K (2*a+1) (2*d)) (L : ℕ) (V : K → K → K → K → K) :=
  ∀ b, b ≤ L → ∀ r t k l : ℕ, r+b < d → t < d+b → k+b < a+1 → l < a+1+b →
    test E V r t k l = 0
end
end Harborth.BasePaper.Spoke.Keys
