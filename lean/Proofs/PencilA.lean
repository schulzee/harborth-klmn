import TripDeleteBase
import PencilKernel
import PencilLift
import PencilPad
import TripStars

namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.MainConjecture
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a b c w : ℕ}

/-- Assemble the two-odd case of the projective witness from the local
rank lemma and Condition I on the larger of the two spaces. -/
theorem dataA
    (L : Nodes K (2*a+1) (2*b+1) (2*(c+1)))
    (D : TripArc.Stars (2*a+1) (2*b+1) (2*(c+1))) (hw : D.cr ≤ w)
    (kp : Joint L D a b (c+1))
    (hs : ∀ v, LocalSym L D (c+1) c (cap a b (c+1) v) (cap a b c v) v)
    (ho : ∀ v, cap a b (c+1) v = cap a b c v + 1 → LocalOdd L D (c+1) c (cap a b c v) v) :
    ∃ W : AData K a b c w, ∀ t, W.Y t = 0 → W.α t = 0 := by
  let W := witness L D (a:=a) (b:=b) (c:=c+1) (A:=a) (B:=b) (C:=c)
    (by omega) (by omega) (by omega) kp (Joint.of_raise L D kp) (star_kernel L D hs)
  exact ⟨W.pad hw,two_zero L D ho⟩

theorem continuousA
    (L : Nodes K (2*a+1) (2*b+1) (2*(c+1)))
    (g : TripArc.Good (2*a+1) (2*b+1) (2*(c+1)) w)
    (kp : ∀ D, Joint L D a b (c+1))
    (hs : ∀ D v, LocalSym L D (c+1) c (cap a b (c+1) v) (cap a b c v) v)
    (ho : ∀ D v, cap a b (c+1) v = cap a b c v + 1 → LocalOdd L D (c+1) c (cap a b c v) v) :
    ∃ W : AData K a b c w, ∀ t, W.Y t = 0 → W.α t = 0 := by
  obtain ⟨P,rfl⟩ := g
  obtain ⟨D,hw⟩ := TripArc.stars P
  exact dataA L D hw (kp D) (hs D) (ho D)

theorem lowerA
    (kp : ∀ D, Joint (generic (2*a+1) (2*b+1) (2*(c+1))) D a b (c+1))
    (hs : ∀ D v, LocalSym (generic (2*a+1) (2*b+1) (2*(c+1)))
      D (c+1) c (cap a b (c+1) v) (cap a b c v) v)
    (ho : ∀ D v, cap a b (c+1) v = cap a b c v + 1 →
      LocalOdd (generic (2*a+1) (2*b+1) (2*(c+1))) D (c+1) c (cap a b c v) v) :
    Harborth.Chain.B TripArc.Good (2*a+1) (2*b+1) (2*(c+1)) := by
  let := charTwo (2*a+1) (2*b+1) (2*(c+1))
  let := infinite (l:=2*a+1) (m:=2*b+1) (n:=2*(c+1)) (by omega)
  intro w g
  obtain ⟨W,hW⟩ := continuousA _ g kp hs ho
  exact boundA W hW

#print axioms continuousA
#print axioms lowerA
end
end Harborth.BasePaper.Pencil
