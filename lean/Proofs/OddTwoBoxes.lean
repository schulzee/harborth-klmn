import OddTwoBoxDefs
import OddTwoStarGrow
namespace Harborth.EvenStage.OddTwo.Late
open Harborth.EvenStage.OddTwo.Star
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ}
set_option maxHeartbeats 1600000

theorem boxes (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d))
    (B : Arr K a d) (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : D.JointIndependent)
    (hb : cap (i+1) B) (seed : Seed D r c B) : Boxes D r c B := by
  have first (k t l : ℕ) (hk : k ≤ a) (ht : t ≤ d) (hl : l ≤ a+1) :
      U D c (top B) k t l = 0 := by
    apply grow D c B ha hd ind (Fin.last (d+1))
    intro j e w nz h hh
    have lim := hb _ _ _ _ nz
    simp only [bounds,Cap,Side,Fin.val_last] at lim
    apply seed.1
    · omega
    · unfold extra; split <;> omega
    · omega
  have high (k t l : ℕ) (hk : k ≤ a) (ht : t < d+2) (hl : l ≤ a+1) :
      U D c (top B) k t l = 0 := by
    apply grow D c B ha hd ind (Fin.last (d+1))
    intro j e w nz h hh
    have lim := hb _ _ _ _ nz
    simp only [bounds,Cap,Side,Fin.val_last] at lim
    exact first _ _ _ (by omega) (by unfold extra; split <;> omega) (by omega)
  have low (k t l : ℕ) (hk : k ≤ a) (ht : t < d) (hl : l ≤ a) :
      U D c (mid B) k t l = 0 := by
    have eq := seed.2 k t l hk ht hl
    simpa [first k (t+1) l hk (by omega) (by omega),
      first k t l hk ht.le (by omega),first k d l hk le_rfl (by omega)] using eq
  refine ⟨high,?_⟩
  intro k t l hk ht hl
  apply grow D c B ha hd ind ⟨d,by omega⟩
  intro j e w nz h hh
  have lim := hb _ _ _ _ nz
  simp only [bounds,Cap,Side] at lim
  exact low _ _ _ (by omega) (by unfold extra; split <;> omega) (by omega)
#print axioms boxes
end
end Harborth.EvenStage.OddTwo.Late
