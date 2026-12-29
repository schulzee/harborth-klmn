import EvenScalarEvolution
/-! The scalar criterion on an arbitrary column-first solution, with
no assumptions about squares, half tests, later divisions, or rank. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))
variable (ha : 3 ≤ a) (hd : 3 ≤ d)

def iterate (J : EvenScalar.Coeff K) : ℕ → EvenScalar.Coeff K
  | 0 => J
  | i+1 => next (iterate J i)

/-- Exactly the conditions in #204, §§1 and 2, on T₂. -/
structure Solution (J : EvenScalar.Coeff K) : Prop where
  support : Supported a d J
  alternating : Exchange J
  crossing : OrderOne.Crossed D (poly a d J)
  tiers : AllTiers a d (OrderOne.Ftest D r t (poly a d J))

variable {D r t} {J : EvenScalar.Coeff K} [CharP K 2] [Infinite K]
variable (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
variable (ind : (grid D ha hd).Independent) (cols : (grid D ha hd).IndependentCols)

omit [Infinite K] in
theorem bits (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d)) :
    Binary (OrderOne.Pmask D r t) := OrderOne.binary_mask D r t

include ha hd
omit [Infinite K] [CharP K 2] in
theorem Solution.keys (sol : Solution D r t J) :
    AllTiers a d ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J) := by
  rw [tests_eq]
  exact sol.tiers

include ho ind cols
theorem Solution.valid (sol : Solution D r t J) (i : ℕ)
    (b : ((grid D ha hd).run (OrderOne.Pmask D r t) (OrderOne.Vmask D r)
      (D.tournaments adj) (iterate J)).Before (grid D ha hd) (OrderOne.Pmask D r t) i) :
    (grid D ha hd).Valid (OrderOne.Pmask D r t) (OrderOne.Vmask D r)
      (D.tournaments adj) (iterate J) i ∧ OrderOne.Crossed D (poly a d (iterate J i)) := by
  have s := sol.keys ha hd
  have base : (grid D ha hd).Valid (OrderOne.Pmask D r t) (OrderOne.Vmask D r)
      (D.tournaments adj) (iterate J) 0 :=
    ⟨sol.support.start,sol.alternating,base_A D r t ha hd ho adj ind sol.support sol.alternating
      sol.crossing s⟩
  induction i with
  | zero => exact ⟨base,sol.crossing⟩
  | succ i ih =>
    obtain ⟨v,c⟩ := ih (b.mono (by omega))
    have step (j : ℕ) : iterate J (j+1) = next (iterate J j) := rfl
    have half := Valid.half ha hd ind (bits D r t) cols step base v s b
    obtain ⟨div,_⟩ := v.completed ha hd ind (bits D r t) cols step (b i (by omega))
    have cap := div.caps v.caps
    have cross : OrderOne.Crossed D (poly a d (iterate J (i+1))) := by
      intro p j q k ne neq z
      have e := c p j q k ne neq z
      rw [poly_div cap div,← CharTwo.sub_eq_add] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (D.hx.ne ne))
    have ex := successor_exchange D r t ha hd ho adj ind v.caps div v.alt cross v.stage
    exact ⟨⟨cap,ex,next_A D r t ha hd ho adj ind v.caps div ex cross v.stage half⟩,cross⟩

theorem Solution.inputs (sol : Solution D r t J) :
    (grid D ha hd).StageInputs (OrderOne.Pmask D r t) (OrderOne.Vmask D r) (D.tournaments adj)
      (iterate J) := by
  refine ⟨cols,fun _ => rfl,sol.support,sol.keys ha hd,?_,?_⟩
  · exact fun i b _ => (sol.valid ha hd ho adj ind cols i b).1.alt
  exact fun i b _ _ => (sol.valid ha hd ho adj ind cols i b).1.stage

include adj in
theorem Solution.detect (sol : Solution D r t J) :
    (grid D ha hd).X (OrderOne.Pmask D r t) J = 0 ↔ J = 0 := by
  have E := sol.inputs ha hd ho adj ind cols
  simpa only [iterate] using E.detect ha hd ind (bits D r t)

#print axioms Solution.detect
end
end Harborth.EvenScalar.Grid
