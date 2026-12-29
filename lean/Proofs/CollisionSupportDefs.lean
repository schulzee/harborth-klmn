import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-! Card 123, Proposition 2(a,e). Coordinates 0,1,2,3 are u,s,v,Y.
The index L = 0 denotes the pure grid space with only the four sum caps. -/
namespace Harborth.Collision
open MvPolynomial
noncomputable section
abbrev Poly (K : Type) [Field K] := MvPolynomial (Fin 4) K
abbrev Exp := Fin 4 →₀ ℕ
variable {K : Type} [Field K]

def Caps (a d L : ℕ) (m : Exp) : Prop :=
  m 0 + m 2 ≤ 2*d-2 ∧ m 1 + m 3 ≤ 2*a-2 ∧
  m 0 + m 3 ≤ a+d-3 ∧ m 1 + m 2 ≤ a+d-3 ∧
  (L = 0 ∨ (m 0 ≤ d+L-1 ∧ m 2 ≤ d+L-1 ∧ m 1 ≤ a+L-1 ∧ m 3 ≤ a+L-1 ∧
    m 0 + 1 ≤ m 1 + d ∧ m 1 + 1 ≤ m 0 + a ∧
    m 2 + 1 ≤ m 3 + d ∧ m 3 + 1 ≤ m 2 + a))

def Supported (P : Exp → Prop) (J : Poly K) := ∀ m, coeff m J ≠ 0 → P m

def swapSlots : Poly K →ₐ[K] Poly K :=
  aeval (fun i => X (![2,3,0,1] i : Fin 4))

def diagonal : Poly K →ₐ[K] Poly K :=
  aeval (fun i => X (![0,1,0,1] i : Fin 4))

def Alternating (J : Poly K) := swapSlots J = J ∧ diagonal J = 0

def Space (a d L : ℕ) (J : Poly K) := Alternating J ∧ Supported (Caps a d L) J

def trace (i : Fin 4) (x : K) : Poly K →ₐ[K] Poly K :=
  aeval (fun j => if j = i then C x else X j)

def factor (i : Fin 4) (x : K) : Poly K := X i + C x

end
end Harborth.Collision
