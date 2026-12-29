import OddTwoDefs
import EightTests

namespace Harborth.EvenStage.OddTwo
open OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

/-- First shift. The minimum column degree costs e+1-a. The unshifted
row still has minimum degree f+1-d. -/
def ColSupport (a d f g e h : ℕ) :=
  let t := e+1-a
  f+1-d ≤ e ∧ e+h+2 ≤ 2*a ∧ f+t ≤ d+1 ∧ f+t+g+2 ≤ 2*d ∧ f+t+h+3 ≤ a+d

lemma col_hit {A : Arr K a d}
    (cap : ∀ i j k l, A i j k l ≠ 0 → orig a d 2 ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1)
      ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1))
    {i j k l} (src : Source A i j k l) : ColSupport a d i.val j.val k.val l.val := by
  obtain ⟨_,⟨p,q,eq,le,ne⟩,high⟩ := SliceHit.extract (t:=k.val+1-a) src (by
    rintro u ⟨p,q,e,_,ne⟩
    have := cap p q k l ne
    unfold orig at this
    omega)
  have := cap p q k l ne
  unfold orig caps at this
  unfold ColSupport
  omega

lemma row_hit {A : Arr K a d}
    (cap : ∀ i j k l, A i j k l ≠ 0 → ColSupport a d i.val j.val k.val l.val)
    {i j k l} (src : Source (OrderOne.Shift.switch A) k l i j) :
    k.val+l.val+2 ≤ 2*a ∧ Side a d i.val j.val k.val l.val := by
  obtain ⟨_,⟨p,q,eq,le,ne⟩,high⟩ := SliceHit.extract (t:=i.val+1-d) src (by
    rintro u ⟨p,q,e,_,ne⟩
    have := cap i j p q ne
    unfold ColSupport at this
    omega)
  have := cap i j p q ne
  unfold ColSupport at this
  unfold Side
  omega

#print axioms col_hit
#print axioms row_hit
end
end Harborth.EvenStage.OddTwo
