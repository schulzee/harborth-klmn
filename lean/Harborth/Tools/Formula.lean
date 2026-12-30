import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic
import Harborth.Statement

/-!
# Harborth's number
The values of `z` at even and odd numbers, the rule `z_add`, and the symmetry of `H`
(`H_comm_12`, `H_comm_13`). Paper: Definition `def:H`.
-/

/-! ### Values -/
section
open scoped BigOperators

namespace Harborth.Formula

lemma z_even (r : ℕ) : z (2 * r) = r * (r - 1) := by
  unfold z
  have h1 : 2 * r / 2 = r := by omega
  have h2 : (2 * r - 1) / 2 = r - 1 := by omega
  rw [h1, h2]

lemma z_odd (r : ℕ) : z (2 * r + 1) = r * r := by
  unfold z
  have h1 : (2 * r + 1) / 2 = r := by omega
  have h2 : (2 * r + 1 - 1) / 2 = r := by omega
  rw [h1, h2]

end Harborth.Formula
end

/-! ### Symmetry -/
section
open scoped BigOperators

namespace Harborth.Formula

/-- Universal Zarankiewicz addition identity `z(x + y) = z(x) + z(y) + (x * y) / 2` for all `x, y : ℕ`. -/
theorem z_add (x y : ℕ) : z (x + y) = z x + z y + x * y / 2 := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
  rcases Nat.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hx : a + a = 2 * a := by omega
    have hy : b + b = 2 * b := by omega
    rw [hx, hy]
    have hxy : 2 * a + 2 * b = 2 * (a + b) := by ring
    have hdiv : 2 * a * (2 * b) / 2 = 2 * a * b := by
      have : 2 * a * (2 * b) = 2 * (2 * a * b) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hxy, hdiv, z_even a, z_even b, z_even (a + b)]
    rcases a with _ | a' <;> rcases b with _ | b'
    · simp
    · simp
    · simp
    · have h1 : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
      simp only [Nat.add_sub_cancel, h1]; ring
  · have hx : a + a = 2 * a := by omega
    rw [hx]
    have hxy : 2 * a + (2 * b + 1) = 2 * (a + b) + 1 := by ring
    have hdiv : 2 * a * (2 * b + 1) / 2 = a * (2 * b + 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    rw [hxy, hdiv, z_even a, z_odd b, z_odd (a + b)]
    rcases a with _ | a'
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  · have hy : b + b = 2 * b := by omega
    rw [hy]
    have hxy : 2 * a + 1 + 2 * b = 2 * (a + b) + 1 := by ring
    have hdiv : (2 * a + 1) * (2 * b) / 2 = (2 * a + 1) * b := by
      have : (2 * a + 1) * (2 * b) = 2 * ((2 * a + 1) * b) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hxy, hdiv, z_odd a, z_even b, z_odd (a + b)]
    rcases b with _ | b'
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  · have hxy : 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) := by ring
    have hdiv : (2 * a + 1) * (2 * b + 1) / 2 = 2 * a * b + a + b := by
      have : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
      omega
    rw [hxy, hdiv, z_odd a, z_odd b, z_even (a + b + 1)]
    simp only [Nat.add_sub_cancel]; ring

/-- Symmetry of `H` in its arguments (`H l m n = H m l n` and `H l m n = H n m l`). -/
lemma H_comm_12 (l m n : ℕ) : H l m n = H m l n := by
  unfold H
  rw [mul_comm m l]
  ring

lemma H_comm_13 (l m n : ℕ) : H l m n = H n m l := by
  unfold H
  rw [mul_comm n m, mul_comm n l, mul_comm m l]
  ring

end Harborth.Formula
end
