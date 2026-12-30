import Mathlib
import Harborth.Tools.Formula
import Harborth.Tools.Detectors
import Harborth.Tables.Cycles
import Harborth.UpperBound.Placement
import Harborth.UpperBound.GeneralPosition
import Harborth.UpperBound.Segments
import Harborth.UpperBound.AffineArcs

/-!
# Tables with cycles over a field
The form of a table with (B1) that the algebraic part uses: the cycles have coefficients in a field
of characteristic two (`Strip.B1`). The star of a vertex of the third part, and the exchange of two
parts (`Flip`). Paper: Definition `def:table`.
-/

/-! ### Ends -/
section
namespace Harborth.Chains
open Harborth.Formula Harborth.Upper Harborth.Cycles
noncomputable section

namespace PL
variable {l m n : ℕ} {K : Type} [Field K] [CharP K 2]
abbrev first (e : Edge l m n) := (ends e).1
abbrev lastV (e : Edge l m n) := (ends e).2

end PL
end
end Harborth.Chains
end

/-! ### BipartiteEdges -/
section
namespace Harborth.Bip
open Harborth.Upper
open scoped Classical
noncomputable section
variable {M N : ℕ}
abbrev Edge (M N : ℕ) := Fin M × Fin N
def Indep (e d : Bip.Edge M N) := e.1 ≠ d.1 ∧ e.2 ≠ d.2
end
end Harborth.Bip
end

/-! ### Star -/
section
namespace Harborth.Chains.Pencil
open Harborth.Upper Harborth.Cycles
noncomputable section
variable {K : Type} [Field K] {l m n a b c A B C : ℕ}

def starC (k : Fin n) : Fin l ⊕ Fin m → Edge l m n :=
  Sum.elim (fun i => .inr (.inr (k,i))) (fun j => .inr (.inl (j,k)))

variable [CharP K 2]

end
end Harborth.Chains.Pencil
end

/-! ### Permute -/
section
namespace Harborth.Straight
open Harborth.Upper
open scoped Classical
noncomputable section
variable {l m n a b c : ℕ}

/-- A reversal of the vertex and edge labels, read from new to old. -/
structure Flip (l m n a b c : ℕ) where
  v : Vertex a b c ≃ Vertex l m n
  p : Edge a b c ≃ Edge l m n
  left : ∀ e, (ends (p e)).1 = v (ends e).2
  right : ∀ e, (ends (p e)).2 = v (ends e).1

namespace Flip
variable (F : Flip l m n a b c) (D : Drawing l m n)

lemma separate (e d : Edge a b c) : Independent (F.p e) (F.p d) ↔ Independent e d := by
  simp only [Independent,F.left,F.right,ne_eq,Equiv.apply_eq_iff_eq]
  tauto

end Flip

def swapV : Vertex m l n → Vertex l m n
  | .inl j => .inr (.inl j)
  | .inr (.inl i) => .inl i
  | .inr (.inr k) => .inr (.inr k)

def swapE : Edge m l n → Edge l m n
  | .inl (j,i) => .inl (i,j)
  | .inr (.inl (i,k)) => .inr (.inr (k,i))
  | .inr (.inr (k,j)) => .inr (.inl (j,k))

def swapFlip (l m n : ℕ) : Flip l m n m l n where
  v := ⟨swapV,swapV,by rintro (i|j|k) <;> rfl,by rintro (i|j|k) <;> rfl⟩
  p := ⟨swapE,swapE,by rintro (i|j|k) <;> rfl,by rintro (i|j|k) <;> rfl⟩
  left := by rintro (i|j|k) <;> rfl
  right := by rintro (i|j|k) <;> rfl

end
end Harborth.Straight
end

/-! ### TableOverField -/
section
namespace Harborth.Chains.Pencil.Strip
open Harborth.Upper Harborth.Cycles
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l m n : ℕ}

structure B1 (K : Type) [Field K] [CharP K 2] (l m n : ℕ) where
  bit : Edge l m n → Edge l m n → ZMod 2
  diag : ∀ e, bit e e = 1
  adj : ∀ e d, e ≠ d → ¬ Independent e d → bit e d + bit d e = 1
  disjoint : ∀ e d, Independent e d → bit e d = bit d e
  products : ∀ x y : Edge l m n → K,
    cycle PL.first PL.lastV x → cycle PL.first PL.lastV y →
    ∑ e, ∑ d, x e * y d * ZMod.castHom (dvd_refl 2) K (bit e d) = 0

end
end Harborth.Chains.Pencil.Strip
end
