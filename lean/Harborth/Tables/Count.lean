import Mathlib
import Harborth.Tools.Formula
import Harborth.Tools.Detectors
import Harborth.Tables.Cycles
import Harborth.UpperBound.Placement
import Harborth.UpperBound.GeneralPosition
import Harborth.UpperBound.Segments
import Harborth.UpperBound.AffineArcs
import Harborth.Tables.Field
import Harborth.Count.Common.Path
import Harborth.Count.Common.Leading

/-!
# The count of a table, and tables on a rectangle
The number of crossings of a table (`fullCount`) and the restriction of a table to a complete
bipartite graph (`BipTable`). Paper: Definition `def:table`.
-/

/-! ### Count -/
section
namespace Harborth.OddGrid
open Harborth.Upper Harborth.Straight Harborth.Chains.Pencil
open Harborth.Common (F)
open scoped Classical
noncomputable section
variable {l m n : ℕ}

def fullCount (B : Strip.B1 F l m n) : ℕ :=
  (∑ e, ∑ f, if Independent e f ∧ B.bit e f = 1 then 1 else 0)/2

end
end Harborth.OddGrid
end

/-! ### Rectangle -/
section
namespace Harborth.Common
open Finset
variable {a : ℕ} {C : Type} [DecidableEq C]

/-- A bipartite restriction of the binary table. -/
structure BipTable (a : ℕ) (C : Type) [Fintype C] where
  R : A a × C → A a × C → F
  incident : ∀ i p q, p ≠ q → R (p,i) (q,i) + R (q,i) (p,i) = 1
  separate : ∀ i j p q, i ≠ j → p ≠ q → R (p,i) (q,j) = R (q,j) (p,i)
  cycles : ∀ x y : A a × C → F,
    (∀ p, ∑ i, x (p,i) = 0) → (∀ i, ∑ p, x (p,i) = 0) →
    (∀ p, ∑ i, y (p,i) = 0) → (∀ i, ∑ p, y (p,i) = 0) →
    ∑ e, ∑ f, x e * y f * R e f = 0

namespace BipTable
variable [Fintype C]

def rect (p r : A a) (i b : C) : A a × C → F :=
  Pi.single (p,i) 1 + Pi.single (p,b) 1 + Pi.single (r,i) 1 + Pi.single (r,b) 1

theorem rows (p r : A a) (i b : C) (q : A a) : ∑ j, rect p r i b (q,j) = 0 := by
  simp [rect,Pi.single_apply,Prod.mk.injEq,ite_and,sum_add_distrib,CharTwo.add_self_eq_zero,
    ← add_assoc,Finset.sum_ite_irrel]

theorem cols (p r : A a) (i b : C) (j : C) : ∑ q, rect p r i b (q,j) = 0 := by
  simp [rect,Pi.single_apply,Prod.mk.injEq,ite_and,sum_add_distrib,CharTwo.add_self_eq_zero,
    add_assoc,add_left_comm,add_comm]

theorem apply_rect (p r : A a) (i b : C) (f : A a × C → F) :
    ∑ e, rect p r i b e * f e = f (p,i) + f (p,b) + f (r,i) + f (r,b) := by
  simp [rect,Pi.single_apply,add_mul,sum_add_distrib,ite_mul]

def cells (D : BipTable a C) : Cells a C where
  R i j p q := D.R (p,i) (q,j)
  incident := D.incident
  rect b i j p q r := by
    have h := D.cycles _ _ (rows p r i b) (cols p r i b) (rows q r j b) (cols q r j b)
    simp_rw [mul_assoc,← mul_sum,apply_rect] at h
    unfold four
    convert h using 1
    abel

end BipTable
end Harborth.Common
end
