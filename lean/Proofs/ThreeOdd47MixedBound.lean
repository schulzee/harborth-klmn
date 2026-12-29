import ThreeOdd47MixedOrthogonal
import ThreeOdd47MixedSupport

/-! #257 (24) for the actual crossing evaluations. Only the simultaneous
diagonal bound remains as an input on the list side. -/
namespace Harborth.ThreeOdd47.Mixed
open Harborth.EvenStage.Positive.Filtration
open Harborth.TwoEven47 (graphs dualGraphs)
open Harborth.Even47 (F A)
noncomputable section
variable {a h d : ℕ} {Z : Type} [Field Z] [Algebra F Z]
variable (φ : K a h →+* Z) (B : B1 a h (2*d+1)) (b : O d) (t : A (k a h) → Z) (u : O d → Z)

def dimA (j : ℕ) := D u (localA φ B j)
def dimB (j : ℕ) := D u (localB φ B j)

def Diagonal : Prop :=
  ∀ j ≤ min a h, ∀ i ≤ d, 0 < i →
  dimA φ B u j i + dimB φ B u j i ≤ dimA φ B u (j+1) i + dimB φ B u (j+1) i +
    (D u (graphs ((cut B).cells.block t b)) i + D u (dualGraphs ((cut B).cells.block t b)) i)

variable [CharP Z 2]

omit [Algebra F Z] in
theorem initial (hu : Function.Injective u) (b : O d) :
    excess B + outer B + (a:ℤ)^2 - (dimA φ B u 0 d + dimB φ B u 0 (d+1)) ≤ gap B := by
  apply initial_of_mixed φ u hu B (dimA φ B u) (dimB φ B u)
  have h := rank_pair (fun z : ↥(marks B) => scale φ u z.val) (fun z => scale_ne φ u hu z.val)
    ((samples φ B u).domRestrict (sourceA φ u))
    ((samples φ B u).domRestrict (sourceB φ u))
    (fun f g => sample_ortho φ B u f g hu b)
  have e := (Nat.cast_le (α:=ℤ)).mpr h
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Fintype.card_coe,marks_card] at e
  exact e.trans (add_le_add le_rfl (add_le_add
    (kernels φ B u (rowsA φ 0) d).le (kernels φ B u (rowsB φ 0) (d+1)).le))

theorem steps [Infinite Z] (hu : Function.Injective u) (diag : Diagonal φ B b t u) :
    Steps B b t u φ (dimA φ B u) (dimB φ B u) := by
  apply row_steps B b t u φ (localA φ B) (localB φ B)
    (fun z : ↥(marks B) => scale φ u z.val)
    ((samples φ B u).domRestrict (sourceA φ u))
    ((samples φ B u).domRestrict (sourceB φ u)) hu
  exact {
    card := by rw [Fintype.card_coe,marks_card]
    nonzero := fun z => scale_ne φ u hu z.val
    orth := fun f g => sample_ortho φ B u f g hu b
    kerA := (kernels φ B u (rowsA φ 0) d).le
    kerB := (kernels φ B u (rowsB φ 0) (d+1)).le
    incA := fun _ hj c => includeA φ B b c hj
    incB := fun _ hj c => includeB φ B b c hj
    diagonal := diag }

def DiagonalInput : Prop := ∀ {a h d}, 2 ≤ a → 2 ≤ h → 2 ≤ d →
  ∀ B : B1 a h (2*d+1), ∃ b : O d,
    Diagonal (scalar a h (2*d+1)) B b labels outerNodes

theorem inputs (diag : DiagonalInput) : CutInputs := by
  intro a h d ha hh hd G
  obtain ⟨v,hv⟩ := diag ha hh hd G
  let n := 2*d+1
  let : Nonempty (Vars a h n) := ⟨.inr v⟩
  let : Infinite (L a h n) :=
    Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (Vars a h n) F) (L a h n))
  exact ⟨v,_,_,steps (scalar a h n) G v labels outerNodes (outer_injective a h n) hv⟩

theorem list_of_diagonal (diag : DiagonalInput) : ListEstimate := list_estimate (inputs diag)

#print axioms initial
#print axioms steps
#print axioms list_of_diagonal
end
end Harborth.ThreeOdd47.Mixed
