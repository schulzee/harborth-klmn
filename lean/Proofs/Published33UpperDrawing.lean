import Published567Minimum
import TripArcUpper

/-! Regard a good continuous drawing as an ordinary drawing with the
same cost. The hypotheses here allow tangencies. The affine case will
supply the additional local coordinate maps. -/
namespace Harborth.TripArc.Drawing
open Harborth.Upper
noncomputable section
variable {l m n : ℕ} (D : Drawing l m n)

lemma separate_of_nonvertex {e d : Edge l m n} (ne : e ≠ d) {z : Point}
    (nv : z ∉ Set.range D.pos) (a : z ∈ Set.range (D.arc e)) (b : z ∈ Set.range (D.arc d)) :
    Separate e d := by
  by_contra adj
  rcases D.incident e d ne adj z a b with h|h <;> exact nv ⟨_,h.symm⟩

def toOrdinary : Ordinary l m n where
  pos := D.pos
  inj := D.inj
  arc := D.arc
  cont := D.cont
  simple := D.simple
  start := D.start
  finish := D.finish
  noVertex := D.noVertex
  finite := by
    intro e d ne
    by_cases h : Separate e d
    · exact (D.once e d h).finite
    apply (Set.finite_range D.pos).subset
    intro z hz
    by_contra nv
    exact h (D.separate_of_nonvertex ne nv hz.1 hz.2)
  noTriple := by
    intro e d g ed dg eg z nv a b c
    exact D.noTriple e d g (D.separate_of_nonvertex ed nv a b)
      (D.separate_of_nonvertex dg nv b c) (D.separate_of_nonvertex eg nv a c) z a b c

theorem reduced : D.toOrdinary.Reduced where
  clean e d ne adj := Set.eq_empty_iff_forall_notMem.mpr fun _ h =>
    adj (D.separate_of_nonvertex ne h.2 h.1.1 h.1.2)
  once e d sep := fun _ hz _ hw => D.once e d sep hz.1 hw.1

theorem cost_toOrdinary : D.toOrdinary.cost = count D :=
  (D.toOrdinary.count_toDrawing D.reduced).symm

#print axioms cost_toOrdinary
end
end Harborth.TripArc.Drawing

