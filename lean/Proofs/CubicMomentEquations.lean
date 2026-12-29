import CubicMomentSwitch
import CubicMomentShift
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K]

variable [CharP K 2]
variable (D : EvenStage.Data K 11 8) (r : Fin 11) (t : Fin 8) (η : Fin 11 → Fin 8 → Bool)
variable (C : Coeff K 5 4 3) (adj : Adjacency D.matrix)
    (col : Collapse D t η) (keys : (D.along (root r t)).Keys 1 C)
    (row : (D.along (root r t)).RowTrace (a:=5) (d:=4) adj (eval C))
include col keys row

lemma trace_powers (Q : Fin 11 → Tri K 8) (sym : ∀ a, Tri.Sym (Q a))
    (fac : ∀ a u v, eval C u (D.x a) v (D.x a) = (u-v)*Tri.value (Q a) u v)
    (p q j : ℕ) (hq : q ≤ 3) (range : (p ≤ 3 ∧ j ≤ 10) ∨ (p = 4 ∧ j ≤ 9)) :
    ∑ a, lagrangeWeight D.x a ^ 2 * D.x a ^ j *
      response (switched (D.tournaments adj a) (η a)) D.u (Tri.value (Q a)) p q = 0 := by
  let E := D.along (root r t)
  let F := fun k l => E.quad E.lift (traceInput (eval C) p q k l)
  let Z' := Z (D.tournaments adj) D.x D.u (fun a => Tri.value (Q a)) p q
  have base (k l : ℕ) (hk : k ≤ 5) (hl : l ≤ 5) : Z' (k+l) = F k l :=
    row _ fac p q k l (by omega) (by omega) hk hl
  let k := min j 3
  let l := j-k
  have split : j = k+l := by omega
  have start : Z' j = F k l := by
    by_cases small : j ≤ 8
    · rw [split]
      exact base _ _ (by omega) (by omega)
    rcases show j = 9 ∨ j = 10 by omega with hj|hj
    · have h := shift E C keys p q 3 5 0 (by decide) (by omega) (by omega) (by decide) (by decide)
      rw [show k = 3 by omega,show l = 6 by omega,hj]
      exact (base 4 5 (by decide) (by decide)).trans h
    have h := shift E C keys p q 4 5 0 (by decide) (by omega) (by omega) (by decide) (by decide)
    have w := shift E C keys p q 3 6 1 (by decide) (by omega) (by omega) (by decide) (by decide)
    rw [show k = 3 by omega,show l = 7 by omega,hj]
    exact (base 5 5 (by decide) (by decide)).trans (h.trans w)
  rw [split,switch_moment D (D.tournaments adj) η C Q sym fac]
  change Z' (k+l) + _ = _
  rw [← split,start]
  have path : F k l = correction D η (traceInput (eval C) p q k l) :=
    collapse_path D r t η C col p q k l (by omega) hq (by omega) (by omega) (by omega)
  rw [path,CharTwo.add_self_eq_zero]

#print axioms trace_powers
end
end Harborth.BasePaper.Spoke.Cubic
