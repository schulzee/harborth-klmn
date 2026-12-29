import TwoEven47InjectSystem
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}

structure Core (G : B1 a b) (T : Tail a b) (J : Poly a b) extends Regular G T where
  cen : center T J ∈ central a b
  sym : rev J = J
  vanJ : Vanish G J

structure Next (G : B1 a b) (T : Tail a b) (J : Poly a b) extends Strong G T where
  cen : center T J ∈ deep a b
  sym : rev J = J
  vanJ : Vanish G J

end
end Harborth.TwoEven47.Inject
