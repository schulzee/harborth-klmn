import Even47Isotropic
import StripFormOrder

/-! #270, Input 1. The table is the existing binary tripartite cycle pairing.
We keep all n vertices and choose one hub, without assuming an order on its ports. -/
namespace Harborth.ThreeOdd47
open Finset Module Harborth.BasePaper.Pencil
open Harborth.Even47 (F weight)
noncomputable section

abbrev O (a : ℕ) := Fin (2*a+1)
abbrev T (a h : ℕ) := O a ⊕ O h
abbrev Grid (a h : ℕ) := O a × O h
abbrev B1 (a h n : ℕ) := Strip.B1 F (2*a+1) (2*h+1) n
abbrev K (a h : ℕ) := FractionRing (MvPolynomial (T a h ⊕ T a h) F)
variable {a h n : ℕ}

def node (i : T a h ⊕ T a h) : K a h :=
  algebraMap (MvPolynomial _ F) (K a h) (MvPolynomial.X i)
def x (p : O a) : K a h := node (.inl (.inl p))
def y (q : O h) : K a h := node (.inl (.inr q))
def lam (t : T a h) : K a h := node (.inr t)

theorem independent (a h : ℕ) : AlgebraicIndependent F (node (a:=a) (h:=h)) := by
  let φ := IsScalarTower.toAlgHom F (MvPolynomial (T a h ⊕ T a h) F) (K a h)
  rw [show node (a:=a) (h:=h) = φ ∘ MvPolynomial.X from rfl]
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  exact (MvPolynomial.algebraicIndependent_X _ _).map' inj

theorem xin : Function.Injective (x (a:=a) (h:=h)) :=
  (independent a h).injective.comp (Sum.inl_injective.comp Sum.inl_injective)
theorem yin : Function.Injective (y (a:=a) (h:=h)) :=
  (independent a h).injective.comp (Sum.inl_injective.comp Sum.inr_injective)
theorem lin : Function.Injective (lam (a:=a) (h:=h)) :=
  (independent a h).injective.comp Sum.inr_injective

def crossings (B : B1 a h n) : Finset (Grid a h × Grid a h) :=
  univ.filter fun z => z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2 ∧ B.bit (.inl z.1) (.inl z.2) = 1
def excess (B : B1 a h n) : ℤ := (crossings B).card - (a:ℤ)^2*h^2

abbrev Box (l m k : ℕ) := Fin l × Fin m × Fin k
def mask (B : B1 a h n) (v : Fin n) (p : O a) (q : O h) (t : T a h) :=
  algebraMap F (K a h) (B.bit (.inl (p,q)) (starC v t))

def test (B : B1 a h n) (v : Fin n) (l m L M : ℕ) :
    Matrix (Box L M (a+h+1)) (Box l m (a+h+1)) (K a h) :=
  Matrix.of fun g f => ∑ p : O a, ∑ q : O h, ∑ t : T a h,
    weight x p * weight y q * weight lam t * mask B v p q t *
    x p ^ (f.1.val+g.1.val) * y q ^ (f.2.1.val+g.2.1.val) *
    lam t ^ (f.2.2.val+g.2.2.val)

def zeroA (a h l m : ℕ) : Matrix (O a × Fin m) (Box l m (a+h+1)) (K a h) :=
  Matrix.of fun r f => if r.2 = f.2.1 then
    x r.1 ^ f.1.val * lam (.inl r.1) ^ f.2.2.val else 0
def zeroB (a h l m : ℕ) : Matrix (O h × Fin l) (Box l m (a+h+1)) (K a h) :=
  Matrix.of fun r f => if r.2 = f.1 then
    y r.1 ^ f.2.1.val * lam (.inr r.1) ^ f.2.2.val else 0

/-- Orthogonality to the constrained tests is membership in the row space
of the test constraints. This counts coefficients, not multipliers. -/
def QA (B : B1 a h n) (v : Fin n) (j : ℕ) :=
  LinearMap.ker (zeroA a h (a+1-j) (h-j)).mulVecLin ⊓
    (LinearMap.range (zeroB a h (a+j) (h+1+j)).transpose.mulVecLin).comap
    (test B v (a+1-j) (h-j) (a+j) (h+1+j)).mulVecLin

def QB (B : B1 a h n) (v : Fin n) (j : ℕ) :=
  LinearMap.ker (zeroB a h (a-j) (h+1-j)).mulVecLin ⊓
    (LinearMap.range (zeroA a h (a+1+j) (h+j)).transpose.mulVecLin).comap
    (test B v (a-j) (h+1-j) (a+1+j) (h+j)).mulVecLin

def qA (B : B1 a h n) (v : Fin n) (j : ℕ) := finrank (K a h) (QA B v j)
def qB (B : B1 a h n) (v : Fin n) (j : ℕ) := finrank (K a h) (QB B v j)
def r (B : B1 a h n) (v : Fin n) (j : ℕ) := qA B v j + qB B v j
def b0 (B : B1 a h n) (v : Fin n) : ℤ := qB B v 0 - (a:ℤ)^2

def price (B : B1 a h n) (v : Fin n) :=
  b0 B v + ∑ i ∈ range (min a h), (r B v (i+1) : ℤ)
def SPo : Prop := ∀ {a h n}, 2 ≤ a → 2 ≤ h → ∀ (B : B1 a h n) (v : Fin n),
  price B v ≤ excess B

#print axioms independent
end
end Harborth.ThreeOdd47
