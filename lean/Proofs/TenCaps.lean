import TenDefs
import EvenTranslateLead

/-! The two leading support reductions for the 9 by 10 grid. -/
namespace Harborth.EvenStage.Ten
open Finset OrderOne.Shift Harborth.Paper1
noncomputable section
variable {K : Type} [Field K]

def CapCol (f g e h : ℕ) :=
  Cap f g e h ∧ f ≤ e + 4 ∧ f+e+h ≤ 9 ∧ f+e+g ≤ 11

def CapRow (f g e h : ℕ) :=
  Cap f g e h ∧ (4 ≤ e → f ≤ 4) ∧ (f = 6 → e ≤ 1) ∧
    (f = 5 → e ≤ 3 ∧ (e = 3 → h = 0 ∧ g ≤ 2))

theorem col_cap {A : Arr K}
    (cap : ∀ i j k l, A i j k l ≠ 0 → orig 4 5 2 ((i.val:ℤ)-5+1) ((k.val:ℤ)-4+1)
      ((j.val:ℤ)-5+1) ((l.val:ℤ)-4+1))
    {i j k l} (src : Source A i j k l) : CapCol i.val j.val k.val l.val := by
  obtain ⟨_,⟨p,q,eq,le,ne⟩,high⟩ := SliceHit.extract (t:=k.val-3) src (by
    rintro u ⟨p,q,e,_,ne⟩
    have := cap p q k l ne
    unfold orig at this
    omega)
  have := cap p q k l ne
  unfold orig caps at this
  unfold CapCol Cap
  omega

theorem row_cap {A : Arr K}
    (cap : ∀ i j k l, A i j k l ≠ 0 → CapCol i.val j.val k.val l.val)
    {i j k l} (src : Source (OrderOne.Shift.switch A) k l i j) :
    CapRow i.val j.val k.val l.val := by
  obtain ⟨_,⟨p,q,eq,le,ne⟩,high⟩ := SliceHit.extract (t:=i.val-4) src (by
    rintro u ⟨p,q,e,_,ne⟩
    have := cap i j p q ne
    unfold CapCol at this
    omega)
  have := cap i j p q ne
  unfold CapCol Cap at this
  unfold CapRow Cap
  omega

#print axioms col_cap
#print axioms row_cap

end
end Harborth.EvenStage.Ten
