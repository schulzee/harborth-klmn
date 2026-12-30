import Harborth.Count.Odd.Extension
import Harborth.Count.Odd.Moment

/-!
# One grid: systems of lift type: Systems
Paper: Sections `sec:lifts` and `sec:systems`.
Parts: Slots, Systems, Prepare, Raw. Last result: `RawSpace`.
-/

/-! ### Slots -/
section
namespace Harborth.OddGrid.Slot
open Finset MvPolynomial Harborth.Chains.Pencil
open Harborth.Common (weight)
open Harborth.OddGrid.Mixed (entry)
noncomputable section
variable {a b : ℕ}

abbrev Pred := ℕ → ℕ → ℕ → ℕ → Prop
def mono (i j k l : ℕ) : Poly a b := X 0 ^ i * X 1 ^ j * X 2 ^ k * X 3 ^ l
def span (a b : ℕ) (p : Pred) : Submodule (K a b) (Poly a b) :=
  Submodule.span _ {f | ∃ i j k l, p i j k l ∧ f = mono i j k l}
def xi : Poly a b := X 0 + X 2
def eta : Poly a b := X 1 + X 3
def v : Poly a b := X 2 * X 3
def diag (f : Poly a b) : Poly a b := rename ![0,1,0,1] f
def central (a b : ℕ) := span a b fun i j k l => i < a ∧ j < b ∧ k < a ∧ l < b
def four (a b : ℕ) (r s t u : ℕ) := span a b fun i j k l =>
  i+k < r ∧ j+l < s ∧ i+l < t ∧ j+k < u

abbrev Kernel (a b : ℕ) := Grid a b → Grid a b → K a b
def wt (p : Grid a b) : K a b := weight x p.1 * weight y p.2
def fold (C : Kernel a b) : Poly a b →ₗ[K a b] K a b :=
  ∑ p, ∑ q, (wt p * wt q * C p q) • atPair p q

theorem fold_apply (C : Kernel a b) (f : Poly a b) :
    fold C f = ∑ p, ∑ q, wt p * wt q * C p q * atPair p q f := by
  simp only [fold,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

variable (B : B1 a b 1)
def rect : Kernel a b := fun p q => entry B (.inl p) (.inl q)
def spoke : Kernel a b := fun p q =>
  entry B (.inl p) (starC 0 (.inl q.1)) + entry B (.inl p) (starC 0 (.inr q.2))
def R := fold (rect B)
def M := fold (spoke B)

theorem at_mono (p q : Grid a b) (i j k l : ℕ) :
    atPair p q (mono i j k l) = x p.1 ^ i * y p.2 ^ j * x q.1 ^ k * y q.2 ^ l := by
  simp [atPair,mono]

end
end Harborth.OddGrid.Slot
end

/-! ### Systems -/
section
namespace Harborth.OddGrid.Slot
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

end
end Harborth.OddGrid.Slot
end

/-! ### Prepare -/
section
namespace Harborth.OddGrid.Slot
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

def col : Kernel a b := fun p q =>
  if p.2 = q.2 ∧ p.1 ≠ q.1 then rect G p q else 0
def row : Kernel a b := fun p q =>
  if p.1 = q.1 ∧ p.2 ≠ q.2 then rect G p q else 0

def StartX (S : System a b) : Prop := ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ j ≤ b,
  fold (col G) (S.J * mono g (h+j) e 0) =
    M G ((mono e j g h + mono g j e h) * S.r 0)

def StartY (S : System a b) : Prop := ∀ e ≤ b, ∀ g ≤ b, ∀ h ≤ a, ∀ j ≤ a,
  fold (row G) (S.J * mono (h+j) g 0 e) =
    M G ((mono j e h g + mono j g h e) * S.r 0)

structure Prepared (S : System a b) : Prop where
  kind : Lift G S ∨ Central G S
  vanish : ordered G S.J = 0
  startX : StartX G S
  startY : StartY G S

def TransferGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ G : B1 a b 1,
  ∀ S : System a b, Prepared G S → Entry (Next G) S.J

end
end Harborth.OddGrid.Slot
end

/-! ### Raw -/
section
namespace Harborth.OddGrid.Slot
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

/-- The lift construction must choose a presentation for each vector of W.
The extra mixed equation at level zero holds across that whole family. -/
structure RawSpace (W : Submodule (K a b) (Poly a b)) where
  size : (a:ℤ)^2*b^2 + price G 0 ≤ Module.finrank (K a b) W
  finite : FiniteDimensional (K a b) W
  sys : W → System a b
  lift : ∀ f, Lift G (sys f)
  present : ∀ f, f.val = (sys f).direct
  mixed : ∀ f g, M G (wz * (sys f).A.r 0 * (sys g).B.r 0) = 0

end
end Harborth.OddGrid.Slot
end
