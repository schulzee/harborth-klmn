import StripFormB1
import StripForm

/-! Card 120, Definition 4. Use exactly the binary pairing and the
strict total orders of the C stars. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Upper Harborth.Ribbon
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l m n : ℕ}

structure B1 (K : Type) [Field K] [CharP K 2] (l m n : ℕ) where
  bit : Edge l m n → Edge l m n → ZMod 2
  diag : ∀ e, bit e e = 1
  adj : ∀ e d, e ≠ d → ¬ Separate e d → bit e d + bit d e = 1
  disjoint : ∀ e d, Separate e d → bit e d = bit d e
  products : ∀ x y : Edge l m n → K,
    cycle PL.first PL.lastV x → cycle PL.first PL.lastV y →
    ∑ e, ∑ d, x e * y d * ZMod.castHom (dvd_refl 2) K (bit e d) = 0

namespace B1
variable (R : B1 K l m n)

def before (k : Fin n) (i j : Fin l ⊕ Fin m) :=
  i ≠ j ∧ R.bit (starC k i) (starC k j) = 1

def TC := ∀ k, IsStrictTotalOrder _ (R.before k)

private lemma enumerate {I : Type} [Fintype I] (r : I → I → Prop)
    (hr : IsStrictTotalOrder I r) {p : ℕ} (size : Fintype.card I = p) :
    ∃ e : I ≃ Fin p, ∀ i j, e i < e j ↔ r i j := by
  classical
  let : LinearOrder I := linearOrderOfSTO r
  let e := Fintype.orderIsoFinOfCardEq I size
  exact ⟨e.symm.toEquiv,fun _ _ => e.symm.lt_iff_lt⟩

variable (tc : R.TC)
include tc in
lemma sorted (k : Fin n) : ∃ e : (Fin l ⊕ Fin m) ≃ Fin (l+m),
    ∀ i j, e i < e j ↔ R.before k i j := by
  exact enumerate _ (tc k) (by simp)

def form (tc : R.TC) : Parallel.Form K l m n where
  matrix e d := ZMod.castHom (dvd_refl 2) K (R.bit e d)
  ortho := of_products _ R.products
  ord k := (R.sorted tc k).choose
  order k i j ne := by
    have eq := (R.sorted tc k).choose_spec i j
    split
    · next h => rw [(eq.mp h).2,map_one]
    · next h =>
        have n : R.bit (starC k i) (starC k j) ≠ 1 := fun z => h (eq.mpr ⟨ne,z⟩)
        have z := ((show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) _).resolve_right n
        rw [z,map_zero]

lemma hit_iff (tc : R.TC) (e d : Edge l m n) :
    Parallel.Hit (R.form tc) e d ↔ ¬ Separate e d ∨ R.bit e d = 1 ∨ R.bit d e = 1 := by
  by_cases sep : Separate e d
  · rw [R.disjoint e d sep]
    unfold Parallel.Hit
    dsimp [form]
    rw [R.disjoint e d sep]
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (R.bit d e) with h|h <;> simp [h]
  exact ⟨fun _ => .inl sep,fun _ => .inl sep⟩

#print axioms form
#print axioms hit_iff
end B1
end
end Harborth.BasePaper.Pencil.Strip
