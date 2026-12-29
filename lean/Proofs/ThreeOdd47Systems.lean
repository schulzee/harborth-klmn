import ThreeOdd47Slots

/-! R96 §7. The tail recursion and finite support determine the tails uniquely. -/
namespace Harborth.ThreeOdd47.Slot
open Finset MvPolynomial
noncomputable section
variable {a b : ℕ}

structure Tail (a b : ℕ) where
  e : ℕ → Poly a b
  r : ℕ → Poly a b
  recurs : ∀ i, r i = e i + v * r (i+1)
  finite : ∃ n, ∀ i ≥ n, r i = 0

structure System (a b : ℕ) where
  A : Tail a b
  B : Tail a b

def System.r (S : System a b) (i : ℕ) := S.A.r i + S.B.r i
def System.direct (S : System a b) := S.A.r 0 + rev (S.B.r 0)
def System.J (S : System a b) := S.r 0 + rev (S.r 0)

def shapeA (a b i : ℕ) : Pred := fun x y s t =>
  x+i ≤ a ∧ x < a ∧ y+i < b ∧ s < a ∧ t ≤ b ∧ (x+i < a ∨ (s+1=a ∧ t<b))
def shapeB (a b i : ℕ) : Pred := fun x y s t =>
  y+i ≤ b ∧ y < b ∧ x+i < a ∧ t < b ∧ s ≤ a ∧ (y+i < b ∨ (t+1=b ∧ s<a))
def testA (a b i : ℕ) : Pred := fun x y s t =>
  x < a+i ∧ t < b ∧ ((s<a ∧ y≤b+i) ∨ (0 < i ∧ s=a ∧ y<b+i))
def testB (a b i : ℕ) : Pred := fun x y s t =>
  y < b+i ∧ s < a ∧ ((t<b ∧ x≤a+i) ∨ (0 < i ∧ t=b ∧ x<a+i))

variable (G : B1 a b 1)
structure Lift (S : System a b) : Prop where
  dimA : ∀ i, S.A.e i ∈ span a b (shapeA a b i)
  dimB : ∀ i, S.B.e i ∈ span a b (shapeB a b i)
  vanA : ∀ i E, E ∈ span a b (testA a b i) → M G (wz * S.A.r i * E) = 0
  vanB : ∀ i E, E ∈ span a b (testB a b i) → M G (wz * S.B.r i * E) = 0
  mixA : ∀ i g h : ℕ, g < i → h ≤ i → M G (wz * mono g h 0 0 * S.A.r i * S.B.r 0) = 0
  mixB : ∀ i g h : ℕ, g < i → h ≤ i → M G (wz * mono h g 0 0 * S.B.r i * S.A.r 0) = 0

structure Central (S : System a b) : Prop where
  dimA : ∀ i, S.A.e i ∈ span a b (fun x y s t => x+i < a ∧ y+i < b ∧ s < a ∧ t < b)
  dimB : ∀ i, S.B.e i = 0
  vanA : ∀ i E, E ∈ span a b (fun x y s t => x<a+i ∧ y<b+i ∧ s<a ∧ t<b) →
    M G (wz * S.A.r i * E) = 0

def Next (f : Poly a b) : Prop :=
  ∃ S : System a b, Central G S ∧ ∃ c ∈ central a b, rev c = c ∧ f = S.J + c

/-- §7.2 plus §7.4. We use the subspace W with the exceptional form
annihilated on its first component (§7.2(a)). -/
structure Space (W : Submodule (K a b) (Poly a b)) : Prop where
  size : (a:ℤ)^2*b^2 + price G 0 ≤ Module.finrank (K a b) W
  finite : FiniteDimensional (K a b) W
  isotropic : ∀ f ∈ W, ∀ g ∈ W, pairing G (ordered G f) (ordered G g) = 0
  present : ∀ f ∈ W, ∃ S : System a b, Lift G S ∧ f = S.direct
  zero : ∀ f ∈ W, ordered G f = 0 → diag f = 0

end
end Harborth.ThreeOdd47.Slot
