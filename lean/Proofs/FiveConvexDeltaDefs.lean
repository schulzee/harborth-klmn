import SpokeDeltaReduce
import SpokeCoupledTarget
namespace Harborth.BasePaper.Spoke.FiveConvex
open Harborth.ParallelSmallOdd Pencil Coupled NoPole Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {a d h n : ℕ}
set_option maxHeartbeats 3000000

abbrev Coeff (K : Type) (d : ℕ) := Fin 3 → Fin 3 → Fin d → Fin d → K

def val (J : Coeff K d) (x u y v : K) :=
  ∑ i, ∑ j, ∑ p, ∑ q, J i j p q * u^i.val * v^j.val * x^p.val * y^q.val

def H (J : Coeff K d) (x y : K) :=
  ∑ p, ∑ q, J 2 0 p q * x^p.val * y^q.val

def Caps (J : Coeff K d) := ∀ i j p q, J i j p q ≠ 0 →
    i.val+j.val ≤ 2 ∧ p.val+j.val < d ∧ q.val+i.val < d ∧
    (i=2 → p.val+2 < d) ∧ (j=2 → q.val+2 < d)

def Sym (J : Coeff K d) := ∀ i j p q, J i j p q = J j i q p
end
end Harborth.BasePaper.Spoke.FiveConvex
