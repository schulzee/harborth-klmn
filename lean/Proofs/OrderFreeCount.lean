import Mathlib

/-! Corollary 9 of the row-step search, Hub #200.
Count monomial pairs subject to the four sum caps; each pair has one
orientation, and zero diagonal terms do not contribute. -/

namespace Harborth.OrderFree
open Finset

abbrev Slot := ℕ × ℕ

def slots (n : ℕ) : Finset Slot := range (2*n-2) ×ˢ range (2*n-2)

def caps (n : ℕ) (x y : Slot) : Prop :=
  x.1+y.1 ≤ 2*n-2 ∧ x.2+y.2 ≤ 2*n-2 ∧ x.1+y.2 ≤ 2*n-3 ∧ x.2+y.1 ≤ 2*n-3

instance (n : ℕ) (x y : Slot) : Decidable (caps n x y) := by unfold caps; infer_instance

def ordered (n : ℕ) : Finset (Slot × Slot) :=
  ((slots n) ×ˢ (slots n)).filter fun t => caps n t.1 t.2

def support (n : ℕ) : Finset (Slot × Slot) :=
  (ordered n).filter fun t => toLex t.1 < toLex t.2

variable {n : ℕ} {t : Slot × Slot}

theorem support_caps (h : t ∈ support n) :
    t.1.1+t.2.1 ≤ 2*n-2 ∧ t.1.2+t.2.2 ≤ 2*n-2 ∧
    t.1.1+t.2.2 ≤ 2*n-3 ∧ t.1.2+t.2.1 ≤ 2*n-3 :=
  (mem_filter.mp (mem_filter.mp h).1).2

theorem support_lt (h : t ∈ support n) : toLex t.1 < toLex t.2 := (mem_filter.mp h).2

theorem support_ne (h : t ∈ support n) : t.1 ≠ t.2 :=
  fun eq => (support_lt h).ne (congrArg toLex eq)

end Harborth.OrderFree
