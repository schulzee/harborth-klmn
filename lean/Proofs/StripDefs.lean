import PencilTransport
import CollisionSupportDefs

namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Collision MvPolynomial
noncomputable section
variable {K : Type} [Field K] {l m n : ℕ}

def allowed (a b c r s : ℕ) := r ≤ b+c ∧ s ≤ a+c ∧ c ≤ r+s ∧ r+s ≤ a+b+c

def Support (a b c : ℕ) (J : Collision.Poly K) :=
  Supported (fun m => allowed a b c (m 0) (m 1) ∧ allowed a b c (m 2) (m 3)) J

def δC (K : Type) [Field K] : Collision.Poly K := X 0 * X 3 + X 2 * X 1
def δA (K : Type) [Field K] : Collision.Poly K := X 1 + X 3
def δB (K : Type) [Field K] : Collision.Poly K := X 0 + X 2

def value (J : Collision.Poly K) (p q : K × K) := eval ![p.1,p.2,q.1,q.2] J

def Vanishes (δ J : Collision.Poly K) := ∀ p q, value δ p q = 0 → value J p q = 0

variable (L : Nodes K l m n) (D : TripArc.Stars l m n)

def Contact (J : Collision.Poly K) := ∀ e f, Meets D e f → value J (point L e) (point L f) = 0

def Ker (a b c : ℕ) (J : Collision.Poly K) := Support a b c J ∧ Alternating J ∧ Contact L D J

end
end Harborth.BasePaper.Pencil.Strip
