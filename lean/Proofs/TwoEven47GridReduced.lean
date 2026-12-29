import TwoEven47GridFull
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

def specA (D : B1 a d) (j : ℕ) :=
  ThreeOdd47.coeffs (eqA labA j) (mat labA D j) (rhsA' labA j)
def specB (D : B1 a d) (j : ℕ) :=
  ThreeOdd47.coeffs (eqB labB j) (mat labB D j) (rhsB' labB j)

def limA (D : B1 a d) (j : ℕ) := reduced a (fun i => i.2.2.val) (specA D j)
def limB (D : B1 a d) (j : ℕ) := reduced d (fun i => i.2.2.val) (specB D j)

theorem sizeA (D : B1 a d) (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    finrank (K a d) (spaceA D j) ≤ finrank (K a d) (limA D j) := by
  rw [limA,dim_reduced]
  unfold specA
  change finrank _ (ThreeOdd47.coeffs (zeroA a d j) (moments D j) (rhsA a d j)) ≤ _
  refine Good.specialize (inject a d) ?_ (gm labA D injA) ?_ (fullA ha hd j)
  · intro p i
    simp only [zeroA,eqA,of_apply]
    split
    · exact ((gs labA _).pow _).mul ((gl labA _).pow _)
    exact Good.zero
  · intro p i
    simp only [rhsA,rhsA',of_apply]
    split
    · exact ((gu labA _).pow _).mul ((gl labA _).pow _)
    exact Good.zero

theorem sizeB (D : B1 a d) (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    finrank (K a d) (spaceB D j) ≤ finrank (K a d) (limB D j) := by
  rw [limB,dim_reduced]
  unfold specB
  change finrank _ (ThreeOdd47.coeffs (zeroB a d j) (moments D j) (rhsB a d j)) ≤ _
  refine Good.specialize (inject a d) ?_ (gm labB D injB) ?_ (fullB ha hd j)
  · intro p i
    simp only [zeroB,eqB,of_apply]
    split
    · exact ((gu labB _).pow _).mul ((gl labB _).pow _)
    exact Good.zero
  · intro p i
    simp only [rhsB,rhsB',of_apply]
    split
    · exact ((gs labB _).pow _).mul ((gl labB _).pow _)
    exact Good.zero

theorem sized (D : B1 a d) (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    sigma D j ≤ finrank (K a d) (limA D j) + finrank (K a d) (limB D j) :=
  Nat.add_le_add (sizeA D ha hd j) (sizeB D ha hd j)

#print axioms sizeA
#print axioms sizeB
#print axioms sized
end
end Harborth.TwoEven47.Special
