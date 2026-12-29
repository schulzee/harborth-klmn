import TripHeadline
import TripHeadlineProjective
import TripHeadlinePositive

namespace Harborth.TripArc.Headline
open Harborth.MainConjecture Harborth.Upper Harborth.BasePaper
noncomputable section
variable {l m n : ℕ}

def AllModels (l m n : ℕ) : Prop :=
  Optimal l m n ∧ ordinary l m n = H l m n ∧
  (∀ P : PL l m n, H l m n ≤ P.cr) ∧
  ∃ (g : Place l m n) (v : Valid g) (j : General g)
    (x : Function.Injective fun i => (g i).1),
    crossings g = H l m n ∧ count (affineDrawing v j x) = H l m n ∧
      (PL.ofStraight v x).cr = H l m n

theorem all_of_ordinary (small : min l (min m n) ≤ 7)
    (h : ordinary l m n = H l m n) : AllModels l m n := by
  have opt := through_seven small
  refine ⟨opt,h,?_,?_⟩
  · intro P
    exact h.ge.trans (Nat.sInf_le (s := {w | BasePaper.Good l m n w}) ⟨P,rfl⟩)
  · obtain ⟨g,v,j,x,e,k⟩ := opt.2.2.2.2
    exact ⟨g,v,j,x,e,k,(PL.straight_count v x).trans e⟩

theorem positive (a : 0 < l) (b : 0 < m) (c : 0 < n) (small : min l (min m n) ≤ 7) :
    AllModels l m n :=
  all_of_ordinary small (ordinary_positive headlineProjective a b c small)

#print axioms positive
end
end Harborth.TripArc.Headline
