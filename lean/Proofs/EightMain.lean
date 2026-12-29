import EightAgreement
import EightReduction
import EightField
/-! K567 §9. The order-two pole space is zero on nine or eleven rows
and eight columns for every abstract pairing and every path system. -/
namespace Harborth.EvenStage.Eight
open Harborth.BasePaper Harborth.BasePaper.Spoke
noncomputable section
variable {m h : ℕ}

theorem grid_zero (hm : 4 ≤ m) (hi : m ≤ 5)
    (D : EvenStage.Data (Base m 4 h) (2*m+1) 8)
    (hx : D.x = (grid m 4 h).s) (hu : D.u = (grid m 4 h).t)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing (Base m 4 h) (2*m+1) 8} (hp : Path P) :
    (D.along P).space m 4 2 1 = ⊥ := by
  let := Pencil.charTwo (2*m+1) 8 (2*h+1)
  let := Pencil.infinite (l:=2*m+1) (m:=8) (n:=2*h+1) (by omega)
  obtain ⟨F,hc,hr⟩ := grid_row_subfield m 4 h
  apply via_agreement hm D hx hu ho adj hp
  intro M A ne mom
  exact agreement D M A hm hi F (by rw [hu];exact hc) (by rw [hx];exact hr)
    (by rw [hu];exact grid_cols_alg_independent _ _ _) ne mom

theorem eight (hm : 4 ≤ m) (hi : m ≤ 5)
    (D : EvenStage.Data (Joint (2*m+1) 8) (2*m+1) 8)
    (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing (Joint (2*m+1) 8) (2*m+1) 8} (hp : Path P) :
    (D.along P).space m 4 2 1 = ⊥ :=
  transfer D hx hu ho adj hp fun E x u o a _ p => grid_zero hm hi E x u o a p

#print axioms grid_zero
#print axioms eight
end
end Harborth.EvenStage.Eight
