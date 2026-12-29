import TwoOdd47GridShift
import ThreeOdd47LiftBuild
import ThreeOdd47TaggedPos
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

def spaceA (G : B1 a b 1) (j : ℕ) := coeffs
  (evalA (labA (a:=a) (b:=b)) (a+1-j) (b+1-j))
  (moment G labA (a+1-j) (b+1-j) (a+j) (b+j))
  (evalB labA (a+j) (b+j))ᵀ
def spaceB (G : B1 a b 1) (j : ℕ) := coeffs
  (evalB (labB (a:=a) (b:=b)) (a+1-j) (b+1-j))
  (moment G labB (a+1-j) (b+1-j) (a+j) (b+j))
  (evalA labB (a+j) (b+j))ᵀ

def limA (G : B1 a b 1) (j : ℕ) := reduced a (fun i => i.2.2.val) (spaceA G j)
def limB (G : B1 a b 1) (j : ℕ) := reduced b (fun i => i.2.2.val) (spaceB G j)


def BuildA (G : B1 a b 1) := ∀ j, 1 ≤ j → j ≤ a →
  ∀ u ∈ limA G j, ∃ T : Tail a b, Nonempty (PosA G j T) ∧
    xi * T.e j + topA u ∈ span a b (inside a b)

def BuildB (G : B1 a b 1) := ∀ j, 1 ≤ j → j ≤ b →
  ∀ u ∈ limB G j, ∃ T : Tail a b, Nonempty (PosB G j T) ∧
    eta * T.e j + topB u ∈ span a b (inside a b)

def DivideA (a b : ℕ) := ∀ j, 1 ≤ j → j ≤ a →
  ∀ D ∈ span a b (fun x y s t => y+j≤b ∧ t=b ∧
    ((s<a ∧ x+j≤a) ∨ (s=a ∧ x≤a))), diagA D →
    ∃ U ∈ span a b (fun x y s t => y+j≤b ∧ t=b ∧ s<a ∧ x+j<a), D = xi * U

def DivideB (a b : ℕ) := ∀ j, 1 ≤ j → j ≤ b →
  ∀ D ∈ span a b (fun x y s t => x+j≤a ∧ s=a ∧
    ((t<b ∧ y+j≤b) ∨ (t=b ∧ y≤b))), diagB D →
    ∃ U ∈ span a b (fun x y s t => x+j≤a ∧ s=a ∧ t<b ∧ y+j<b), D = eta * U
end
end Harborth.TwoOdd47
