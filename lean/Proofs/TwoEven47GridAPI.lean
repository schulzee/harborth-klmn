import TwoEven47RecoverLiftBase
import TwoEven47GridFreeTarget
import TwoEven47GridZero
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
def tail (j i : ℕ) (e : ℕ → Slot a d) : Slot a d :=
  ∑ h ∈ range (j+1-i), V a d ^ h * e (i+h)

def deltaA (a d : ℕ) (e : Powers) :=
  e.s+1 = a ∧ e.y+1 = a ∧ e.u+2 ≤ d ∧ e.v+2 ≤ d
def deltaB (a d : ℕ) (e : Powers) :=
  e.u+1 = d ∧ e.v+1 = d ∧ e.s+2 ≤ a ∧ e.y+2 ≤ a

def boxB (a d j : ℕ) (e : Powers) := e.u < d+j ∧ e.s < a+j ∧ e.v < d ∧ e.y ≤ a

def testA (a d j i : ℕ) (e : Powers) :=
  e.y < a ∧ e.v < d ∧ e.s < a+j ∧
    (e.u+2 ≤ d+j ∨ (i=j ∧ e.u+1=d+j ∧ e.y+2 ≤ a))
def testB (a d j i : ℕ) (e : Powers) :=
  e.v < d ∧ e.y < a ∧ e.u < d+j ∧
    (e.s+2 ≤ a+j ∨ (i=j ∧ e.s+1=a+j ∧ e.v+2 ≤ d))

structure ReadyA (D : B1 a d) (j : ℕ) (z : ℕ → Slot a d) where
  e : ℕ → Slot a d
  same : ∀ i, 0 < i → e i = z i
  correction : e 0 + z 0 ∈ spanOf (deltaA a d)
  tests : ∀ i, i ≤ j → ∀ f, testA a d j i f → M D (wz a d * tail j i e * mono f) = 0
  general : ∀ i, i ≤ j → ∀ L ∈ spanOf (box a d j), (∀ p q r, L q p q r = 0) →
    M D (Special.xi a d * tail j i e * L) = 0

structure ReadyB (D : B1 a d) (j : ℕ) (z : ℕ → Slot a d) where
  e : ℕ → Slot a d
  same : ∀ i, 0 < i → e i = z i
  correction : e 0 + z 0 ∈ spanOf (deltaB a d)
  tests : ∀ i, i ≤ j → ∀ f, testB a d j i f → M D (wz a d * tail j i e * mono f) = 0
  general : ∀ i, i ≤ j → ∀ L ∈ spanOf (boxB a d j), (∀ p q t, L q p t p = 0) →
    M D (eta a d * tail j i e * L) = 0

structure ALifts (D : B1 a d) where
  eA : ∀ j : Level a d, ℕ → ↥(limA D j.val) →ₗ[K a d] Slot a d
  shapeA : ∀ j i, i ≤ j.val → ∀ x, eA j i x ∈ spanOf (ShapeA a d j.val i)
  topA : ∀ j x, eA j j.val x = X a d j.val x.val + Y a d j.val x.val
  readyA : ∀ j x, ReadyA D j.val (fun i => eA j i x)

structure BLifts (D : B1 a d) where
  eB : ∀ j : Level a d, ℕ → ↥(limB D j.val) →ₗ[K a d] Slot a d
  shapeB : ∀ j i, i ≤ j.val → ∀ x, eB j i x ∈ spanOf (ShapeB a d j.val i)
  topB : ∀ j, Function.Injective (eB j j.val)
  readyB : ∀ j x, ReadyB D j.val (fun i => eB j i x)

structure Full (D : B1 a d) extends LiftFamily D where
  readyA : ∀ j x, ReadyA D j.val (fun i => eA j i x)
  readyB : ∀ j x, ReadyB D j.val (fun i => eB j i x)

def combine {D : B1 a d} (A : ALifts D) (B : BLifts D) : Full D :=
  ⟨⟨A.eA,B.eB,A.shapeA,B.shapeB,A.topA,B.topB⟩,A.readyA,B.readyB⟩

end
end Harborth.TwoEven47.Positive
