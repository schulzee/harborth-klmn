import ThreeOdd47Extension
import ThreeOdd47Cut

/-! Independent outer labels and scalar transport of both row systems.
The row test in the target is formed by mapping the entries of the
original moment and zero matrices. -/
namespace Harborth.ThreeOdd47
open Matrix Module
open Harborth.Even47 (F A)
noncomputable section
variable {a h n : ℕ}

abbrev Vars (a h n : ℕ) := (T a h ⊕ T a h) ⊕ Fin n
abbrev L (a h n : ℕ) := FractionRing (MvPolynomial (Vars a h n) F)
def coord (i : Vars a h n) : L a h n :=
  algebraMap (MvPolynomial _ F) (L a h n) (MvPolynomial.X i)

theorem generic (a h n : ℕ) :
    AlgebraicIndependent F (coord (a:=a) (h:=h) (n:=n)) := by
  let φ := IsScalarTower.toAlgHom F (MvPolynomial (Vars a h n) F) (L a h n)
  rw [show coord (a:=a) (h:=h) (n:=n) = φ ∘ MvPolynomial.X from rfl]
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  exact (MvPolynomial.algebraicIndependent_X _ _).map' hi

def scalar (a h n : ℕ) : K a h →+* L a h n :=
  IsFractionRing.lift (show Function.Injective
    (MvPolynomial.aeval (R:=F) (fun i : T a h ⊕ T a h => coord (n:=n) (.inl i))).toRingHom from
      (generic a h n).comp Sum.inl Sum.inl_injective)

theorem node_scalar (i : T a h ⊕ T a h) : scalar a h n (node i) = coord (.inl i) := by
  unfold node scalar
  rw [IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X _ _

def labels (i : A (k a h)) : L a h n := coord (.inl (.inr (ix a h i)))
def outerNodes (i : Fin n) : L a h n := coord (.inr i)

theorem independent_labels (a h n : ℕ) :
    AlgebraicIndependent F (labels (a:=a) (h:=h) (n:=n)) :=
  (generic a h n).comp (fun i => .inl (.inr (ix a h i)))
    (Sum.inl_injective.comp (Sum.inr_injective.comp (ix a h).injective))

theorem outer_injective (a h n : ℕ) :
    Function.Injective (outerNodes (a:=a) (h:=h) (n:=n)) :=
  (generic a h n).injective.comp Sum.inr_injective

variable (B : B1 a h n) (v : Fin n) {Z : Type} [Field Z] (φ : K a h →+* Z)
def upA (j : ℕ) := coeffs ((zeroA a h (a+1-j) (h-j)).map φ)
  ((test B v (a+1-j) (h-j) (a+j) (h+1+j)).map φ)
  ((zeroB a h (a+j) (h+1+j))ᵀ.map φ)
def upB (j : ℕ) := coeffs ((zeroB a h (a-j) (h+1-j)).map φ)
  ((test B v (a-j) (h+1-j) (a+1+j) (h+j)).map φ)
  ((zeroA a h (a+1+j) (h+j))ᵀ.map φ)

theorem dim_upA (j : ℕ) : finrank Z (upA B v φ j) = qA B v j :=
  extend_coeffs _ _ _ φ
theorem dim_upB (j : ℕ) : finrank Z (upB B v φ j) = qB B v j :=
  extend_coeffs _ _ _ φ

#print axioms node_scalar
#print axioms independent_labels
#print axioms dim_upA
#print axioms dim_upB
end
end Harborth.ThreeOdd47
