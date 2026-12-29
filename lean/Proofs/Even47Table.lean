import Mathlib

/-! Frozen even paper, §2 and Definition 4.3. The last part is a singleton. -/
namespace Harborth.Even47
open Finset
noncomputable section

abbrev A (a : ℕ) := Fin (2*a)
abbrev T (a d : ℕ) := A a ⊕ A d
abbrev E (a d : ℕ) := (A a × A d) ⊕ T a d
abbrev V (a d : ℕ) := Option (T a d)
abbrev F := ZMod 2
variable {a d : ℕ}

def ends : E a d → Finset (V a d)
  | .inl (p,q) => {some (.inl p), some (.inr q)}
  | .inr t => {some t, none}

def boundary (x : E a d → F) (v : V a d) : F :=
  ∑ e, if v ∈ ends e then x e else 0

structure B1 (a d : ℕ) where
  R : E a d → E a d → F
  diag : ∀ e, R e e = 1
  incident : ∀ e f, e ≠ f → ¬ Disjoint (ends e) (ends f) → R e f + R f e = 1
  separate : ∀ e f, Disjoint (ends e) (ends f) → R e f = R f e
  cycles : ∀ x y, boundary x = 0 → boundary y = 0 →
    ∑ e, ∑ f, x e * y f * R e f = 0

/-- Order by the first endpoint to count each independent pair once. -/
def gridCount (D : B1 a d) : ℕ :=
  (univ.filter fun z : (A a × A d) × (A a × A d) =>
    z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2 ∧ D.R (.inl z.1) (.inl z.2) = 1).card

def excess (D : B1 a d) : ℤ :=
  (gridCount D : ℤ) - (a : ℤ) * (a-1 : ℤ) * d * (d-1 : ℤ)

abbrev K (a d : ℕ) := FractionRing (MvPolynomial (T a d ⊕ T a d) F)
def node (i : T a d ⊕ T a d) : K a d :=
  algebraMap (MvPolynomial _ F) (K a d) (MvPolynomial.X i)
def s (p : A a) : K a d := node (.inl (.inl p))
def u (q : A d) : K a d := node (.inl (.inr q))
def lam (t : T a d) : K a d := node (.inr t)

def weight {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k) (i : ι) :=
  ∏ j ∈ univ.erase i, (x i + x j)⁻¹

theorem node_injective : Function.Injective (node (a:=a) (d:=d)) := by
  exact (IsFractionRing.injective (MvPolynomial _ F) (K a d)).comp MvPolynomial.X_injective

#print axioms node_injective
end
end Harborth.Even47
