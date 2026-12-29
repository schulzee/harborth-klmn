import TripPeelQ
namespace Harborth.TripArc.Peel
open Harborth.Upper
def leg {n : ℕ} (p : Fin 2) : Fin 4 ⊕ Fin n → Edge 2 4 n
  | .inl i => core p i
  | .inr j => A j p
end Harborth.TripArc.Peel
