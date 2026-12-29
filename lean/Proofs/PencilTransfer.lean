import PencilSwap
import PencilBC

namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.TripArc Harborth.MainConjecture Harborth.Chain
noncomputable section

/-- The chain orders the arguments as odd, even, odd. The projective
coordinates place the even part on the radial pencil. -/
def ConditionI (x e z : ℕ) := Valid x z e (x/2) (z/2) (e/2)

theorem condition_iff (a b c : ℕ) :
    ConditionI (2*a+1) (2*c) (2*b+1) ↔ Valid (2*a+1) (2*b+1) (2*c) a b c := by
  unfold ConditionI
  rw [show (2*a+1)/2 = a by omega,show (2*b+1)/2 = b by omega,show 2*c/2 = c by omega]

theorem transfer : Transfer ConditionI where
  symI := fun _ _ _ h => Valid.swap h
  two := fun h => (condition_iff _ _ _).mp h
  oneP := by
    intro a b c h
    apply ((condition_iff a b (c+1)).mp h).extend
      (Function.Embedding.refl _) (Fin.castLEEmb (by omega)) (Function.Embedding.refl _)
  oneQ := by
    intro a b c h
    apply ((condition_iff a c (b+1)).mp h).bc.extend
      (Function.Embedding.refl _) (Function.Embedding.refl _) (Fin.castLEEmb (by omega))
  three := by
    intro a b c _ h
    apply ((condition_iff a b c).mp h).extend
      (Function.Embedding.refl _) (Function.Embedding.refl _) (Fin.castLEEmb (by omega))

theorem projective_real (R : StarRanks) (S : Spectral) : TripArc.Projective ConditionI :=
  projective transfer R S

theorem all_real (R : StarRanks) (S : Spectral) (hI : AllI ConditionI)
    {l m n : ℕ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    TripArc.cr l m n = H l m n ∧ rectilinear l m n = H l m n :=
  TripArc.allReal (projective_real R S) hI hl hm hn

#print axioms transfer
#print axioms all_real
end
end Harborth.BasePaper.Pencil
