import Harborth.OneGrid.EvenSpace.Free
import Harborth.OneGrid.EvenSpace.Move
import Harborth.OneGrid.EvenLifts.Recover

/-!
# One grid: the first space for an even grid: Api
Paper: Section `sec:W1`, Proposition `prop:W1`.
Parts: API, Correct. Last result: `num_correct`.
-/

/-! ### API -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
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
  correction : e 0 + z 0 ∈ spanOf (EvenGrid.Positive.deltaA a d)
  tests : ∀ i, i ≤ j → ∀ f, testA a d j i f → M D (wz a d * tail j i e * mono f) = 0
  general : ∀ i, i ≤ j → ∀ L ∈ spanOf (box a d j), (∀ p q r, L q p q r = 0) →
    M D (Special.xi a d * tail j i e * L) = 0

structure ReadyB (D : B1 a d) (j : ℕ) (z : ℕ → Slot a d) where
  e : ℕ → Slot a d
  same : ∀ i, 0 < i → e i = z i
  correction : e 0 + z 0 ∈ spanOf (EvenGrid.Positive.deltaB a d)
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
end Harborth.EvenGrid.Positive
end

/-! ### Correct -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem twice (L : Slot a d) : L + L = 0 := by
  funext q p t r
  simp only [Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]

def cumul (P : Coeff a d j) : ℕ → Slot a d
  | 0 => kappa P 0
  | m+1 => kappa P (m+1) + V a d * cumul P m

theorem num_correct (hf : f ∈ specA D j) (hn : Normalized f P)
    (m : ℕ) (hm : m ≤ j) :
    conv (numerator P) m + correction P m = Special.xi a d * cumul P m := by
  induction m with
  | zero =>
    change coeffs (numerator P) 0 + correction P 0 = _
    rw [num_eq hf hn _ hm,edge_zero,second_zero,twice,mul_zero,mul_zero,zero_add,add_zero,cumul]
  | succ m ih =>
    rw [conv_succ,add_right_comm,num_eq hf hn _ hm,advance,add_assoc _ (Y _ _ _ _),
      twice, add_zero,add_comm (powT _ _ * _),← move]
    rw [add_assoc,← mul_add,add_comm (xp _ _ * _),← correction,ih (by omega),cumul]
    ring

end
end Harborth.EvenGrid.Positive
end
