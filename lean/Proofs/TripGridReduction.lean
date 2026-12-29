import TripLowOrders
import EvenStageSpoke
import SpokeEvenPairing

namespace Harborth.BasePaper.Spoke
open Harborth.EvenStage
noncomputable section
variable {a d h L : ℕ}

def actualSpace (D : TripArc.Stars (2*a+1) (2*d) (2*h+1)) (i : Fin (2*a+1))
    (j : Fin (2*d)) (L : ℕ) :=
  let G := grid a d h
  ((evenData D G.s G.t G.hs G.ht).along (root i j)).space a d L 1

def Extracts : Prop :=
  ∀ {a d h L : ℕ}, 2 ≤ a → 2 ≤ d → Witness a d h L →
    ∃ (D : TripArc.Stars (2*a+1) (2*d) (2*h+1)) (i : Fin (2*a+1)) (j : Fin (2*d)),
      actualSpace D i j L ≠ ⊥

theorem Extracts.one (ex : Extracts) (ha : 2 ≤ a) (hd : 2 ≤ d) :
    ¬ Witness a d h 1 := by
  intro w
  obtain ⟨D,i,j,bad⟩ := ex ha hd w
  let G := grid a d h
  exact bad (odd_order_one_grid ha hd (evenData D G.s G.t G.hs G.ht) rfl rfl
    (gridBits_orthogonal D) (gridBits_adjacency D) (path_root i j))

theorem Extracts.two_six (ex : Extracts) (ha : 4 ≤ a) : ¬ Witness a 3 h 2 := by
  intro w
  obtain ⟨D,i,j,bad⟩ := ex (by omega) (by decide) w
  let G := grid a 3 h
  exact bad (odd_order_two_six_grid ha (evenData D G.s G.t G.hs G.ht) rfl rfl
    (gridBits_orthogonal D) (gridBits_adjacency D) (path_root i j))

#print axioms Extracts.one
#print axioms Extracts.two_six
end
end Harborth.BasePaper.Spoke
