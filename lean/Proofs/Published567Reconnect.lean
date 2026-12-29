import Published567ChordCross

/-! §2. Reconnection at a round window. If the original pairing meets,
both exchanges are disjoint, so either prescribed exchange is available. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
variable {p q x y c : Point} {r : ℝ}

theorem cross_excludes_exchange (h : Cross p q x y) : ¬ Cross p x q y := by
  intro k
  have e : det x y p - det x y q = det p q y - det p q x := by unfold det;ring
  have t := k.2
  rw [show det p x q = -det p q x by unfold det;ring,
      show det p x y = det x y p by unfold det;ring] at t
  rcases mul_neg_iff.mp h.1 with a|a <;> rcases mul_neg_iff.mp h.2 with b|b <;>
    rcases mul_neg_iff.mp t with d|d <;> linarith

variable (a : square c p = r^2) (b : square c q = r^2)
    (u : square c x = r^2) (v : square c y = r^2) (e : p ≠ q) (d : x ≠ y)
    (px : p ≠ x) (py : p ≠ y) (qx : q ≠ x) (qy : q ≠ y)
include a b u v e d px py qx qy

theorem reconnect :
    Disjoint (_root_.segment ℝ p q) (_root_.segment ℝ x y) ∨
    Disjoint (_root_.segment ℝ p x) (_root_.segment ℝ q y) := by
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp h
  have alt := cross_of_chords a b u v e d px py qx qy ⟨z,hz,hz'⟩
  exact Set.disjoint_left.mpr fun w hw hw' => cross_excludes_exchange alt
    (cross_of_chords a u b v px qy e py qx.symm d ⟨w,hw,hw'⟩)

theorem reconnect_other :
    Disjoint (_root_.segment ℝ p q) (_root_.segment ℝ x y) ∨
    Disjoint (_root_.segment ℝ p y) (_root_.segment ℝ q x) := by
  rw [segment_symm ℝ x y]
  exact reconnect a b v u e d.symm py px qy qx

#print axioms reconnect
#print axioms reconnect_other
end Harborth.Arc.Disks
