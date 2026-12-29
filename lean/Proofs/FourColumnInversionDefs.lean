import SpokeBasisPoly
import SpokeDeltaField
import SpokeNoPoleSample
namespace Harborth.BasePaper.Spoke.Four
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}
abbrev I (a h : ℕ) := Index a 2 h
def col (p : I a h) := p.k+1-h
def hor (p : I a h) := min p.j a + 1 - col p
def orig (p : I a h) (t s : K) := t^p.j*(s/t)^(p.j-2)*(1+s/t)^(col p)
def tilt (p : I a h) (t s : K) := t^p.j*(s/t)^(hor p)*(1+s/t)^(col p)
def Supported (U : I a h → I a h → K) := ∀ p q, U p q ≠ 0 → 2*h+1 ≤ p.k+q.k
def expU (p : I a h) := 2 + hor p - p.j
def raw (U : I a h → I a h → K) (x s v y : K) :=
  ∑ p, ∑ q, U p q * orig p x s * orig q v y
def D1 (U : I a h → I a h → K) (r y : K) :=
  ∑ p, ∑ q, if p.k+1 = h then U p q * r^p.j * y^(q.j-2) else 0
end
end Harborth.BasePaper.Spoke.Four
