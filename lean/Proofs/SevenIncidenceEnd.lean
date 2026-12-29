import SevenIncidenceWitness
import SevenFirst
import SevenRow
/-! K567 §5. The seven-row order-two obstruction is impossible.
The order-one exclusion then gives Condition I for every even width. -/
namespace Harborth.BasePaper.Spoke.Seven
open Pencil

theorem two {d h : ℕ} : ¬ Witness 3 d h 2 := by
  intro w
  obtain ⟨hd,E,r,t,C,nz,ind,ho,adj,ns,mem,deg,mom⟩ := witness w
  let := charTwo 7 (2*d) (2*h+1)
  let := Pencil.infinite (l:=7) (m:=2*d) (n:=2*h+1) (by omega)
  have tr := E.odd_trace (a:=3) r t ind ho adj mem
  have div := Seven.first E C r t hd ns ind adj mem tr deg mom
  exact nz (rowdown E r t ho adj ind (by omega) mem (high_cap E hd C r t ind adj div))

theorem condition {d h : ℕ} (hd : 0 < d) : ConditionI 7 (2*d) (2*h+1) := by
  apply condition_of_exclusion (a:=3) (by decide) hd
  intro L pos _ small width _
  rcases (show L = 1 ∨ L = 2 by omega) with rfl|rfl
  · exact TripArc.extraction.one (by decide) (by omega)
  · exact two

#print axioms two
#print axioms condition
end Harborth.BasePaper.Spoke.Seven
