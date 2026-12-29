import PencilProjective

namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.Ribbon 
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c w : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

/-- Independent pairs with at least one proper segment crossing,
including those whose parity is zero. -/
def Meet (e d : Edge l m n) : Prop :=
  Separate e d ∧ 0 < number (D.pathOf e) (D.pathOf d)

/-- The spectral argument can test the alternating factor at every
proper crossing, since the continuous model counts intersecting pairs. -/
def FacesFull (a b c : ℕ) : Prop :=
  ∃ F : Type, ∀ z : Tensor K (h a b c),
    (∀ v f, starBilin L D c c (cap a b c v) (cap a b c v) v (push (restrict L a b c v) z) f = 0) →
    (∀ e d, Meet D e d → atPair L a b c (symmMap K _ z) e d = 0) →
      Nonempty (FaceData (Vec K (h a b c)) F (weighted (Xmat L a b c) (weight L) z))

def SpectralFull : Prop :=
  ∀ (a b c : ℕ), 0 < c → ∀ D, FacesFull (generic (2*a+1) (2*b+1) (2*c+1)) D a b c

end
end Harborth.BasePaper.Pencil
