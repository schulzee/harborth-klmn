import EvenStage
import ParallelSmallOddSeries

/-! K567, §4. The coefficient order is f,g,e,h. The argument order
for evaluation is the paper's slot order u,s,v,Y. -/
namespace Harborth.BasePaper.Spoke.Extract
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

abbrev Box (K : Type) (m n : ℕ) := Fin m → Fin m → Fin n → Fin n → K

def val (A : Box K m n) (u s v y : K) :=
  ∑ f, ∑ g, ∑ e, ∑ h, A f g e h * u^f.val * s^e.val * v^g.val * y^h.val

def Symm (A : Box K m n) := ∀ f g e h, A f g e h = A g f h e

def Caps (a d L : ℕ) (A : Box K (d+L+1) (a+L+1)) :=
  ∀ f g e h, A f g e h ≠ 0 →
    f.val+g.val < 2*d ∧ e.val+h.val < 2*a ∧ f.val+h.val < a+d ∧ e.val+g.val < a+d ∧
    f.val ≤ e.val+d ∧ e.val ≤ f.val+a ∧ g.val ≤ h.val+d ∧ h.val ≤ g.val+a

def Support (a d L : ℕ) (J : Box K (d+L) (a+L)) :=
  ∀ f g e h, J f g e h ≠ 0 →
    EvenStage.orig a d L ((f.val : ℤ)-d+1) ((e.val : ℤ)-a+1)
      ((g.val : ℤ)-d+1) ((h.val : ℤ)-a+1)

end
end Harborth.BasePaper.Spoke.Extract
