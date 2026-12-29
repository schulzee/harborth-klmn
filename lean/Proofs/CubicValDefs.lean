import EvenStageTri
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Paper2
noncomputable section
variable {K : Type} [Field K]
def test3 (u : Fin 8 → K) (T : Tournament (Fin 8)) (k : Tri K 8) (p q : ℕ) :=
  response T u (fun x y => (x-y)^2 * Tri.value k x y) p q
end
end Harborth.BasePaper.Spoke.Cubic
