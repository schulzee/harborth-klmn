import ArcDefs

namespace Harborth.Arc
variable {m n : ℕ}

def tailSet (D : Drawing m n) (t : E m n → unitInterval) (e : E m n) :=
  D.arc e '' Set.Ici (t e)

def fullSet (D : Drawing m n) (t : E m n → unitInterval) (e : E m n) :=
  _root_.segment ℝ (D.arc e 0) (D.arc e (t e)) ∪ tailSet D t e

end Harborth.Arc
