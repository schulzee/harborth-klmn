import ThreeOdd47LiftExtract
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

def topA (u : SpecVec a b l m) : Poly a b :=
  ∑ i, u i • mono i.1.val i.2.1.val (S a i.2.2.val) (Tm a b i.2.2.val)
def topB (u : SpecVec a b l m) : Poly a b :=
  ∑ i, u i • mono i.1.val i.2.1.val (Tm b a i.2.2.val) (S b i.2.2.val)

def inside (a b : ℕ) : Pred := fun _ _ s t => s<a ∧ t<b

def BuildA (G : B1 a b 1) := ∀ j, 1 ≤ j → j ≤ a →
  ∀ u ∈ limA G j, ∃ T : Tail a b, Nonempty (PosA G j T) ∧
    xi * T.e j + topA u ∈ span a b (inside a b)

def BuildB (G : B1 a b 1) := ∀ j, 1 ≤ j → j ≤ b →
  ∀ u ∈ limB G j, ∃ T : Tail a b, Nonempty (PosB G j T) ∧
    eta * T.e j + topB u ∈ span a b (inside a b)

def DivideA (a b : ℕ) := ∀ j, 1 ≤ j → j ≤ a →
  ∀ D ∈ span a b (fun x y s t => y+j<b ∧ t=b ∧
    ((s<a ∧ x+j≤a) ∨ (s=a ∧ x≤a))), diagA D →
    ∃ U ∈ span a b (fun x y s t => y+j<b ∧ t=b ∧ s<a ∧ x+j<a), D = xi * U

def DivideB (a b : ℕ) := ∀ j, 1 ≤ j → j ≤ b →
  ∀ D ∈ span a b (fun x y s t => x+j<a ∧ s=a ∧
    ((t<b ∧ y+j≤b) ∨ (t=b ∧ y≤b))), diagB D →
    ∃ U ∈ span a b (fun x y s t => x+j<a ∧ s=a ∧ t<b ∧ y+j<b), D = eta * U
end
end Harborth.ThreeOdd47.Slot.Lim
