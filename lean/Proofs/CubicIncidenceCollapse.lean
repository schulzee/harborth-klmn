import CubicIncidenceRectangle
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Family Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K]

def binary (D : EvenStage.Data K 11 8) (p : Row) (i : Fin 8) (q : Row) (j : Fin 8) : ZMod 2 := if D.bit p i q j then 1 else 0

variable [Algebra (ZMod 2) K] (D : EvenStage.Data K 11 8) (t : Fin 8)

lemma binary_map (p i q j) : algebraMap (ZMod 2) K (binary D p i q j) = D.matrix p i q j := by
  simp [binary,EvenStage.Data.matrix,apply_ite]

lemma collapse_of_tests (ind : AlgebraicIndependent (ZMod 2) D.x)
    (z : ∀ j, Tests D.x (fun p q => D.matrix p t q j - D.matrix p t q t)) :
    ∃ η, Collapse D t η := by
  let R := binary D
  have dec (j : Fin 8) := decomposition ind (fun p q => R p t q j - R p t q t)
    (by simpa only [map_sub,R,binary_map] using z j)
  choose f g eq using dec
  let a := fun p j => R p t p j - R p t p t - f j p - g j p
  let η := fun p j => decide (a p j = 1)
  have bit (p j) : algebraMap (ZMod 2) K (a p j) = if η p j then 1 else 0 := by
    unfold η
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (a p j) with z|z <;> simp [z]
  have rep (p q j) : D.matrix p t q j = D.matrix p t q t +
      algebraMap (ZMod 2) K (f j p) + algebraMap (ZMod 2) K (g j q) +
      if p = q then (if η p j then 1 else 0) else 0 := by
    by_cases h : p = q
    · subst q; rw [if_pos rfl,← bit]; simp only [a,R,map_sub,binary_map]; ring
    rw [if_neg h]
    have e := congrArg (algebraMap (ZMod 2) K) (eq j p q h)
    simp only [R,map_sub,map_add,binary_map] at e
    linear_combination e
  refine ⟨η,fun W r c l => ?_⟩
  have e := Switch.collapse (lagrangeWeight D.x) (lagrangeWeight D.u)
    (fun p q => D.matrix p t q t) (fun p j => algebraMap (ZMod 2) K (f j p))
    (fun q j => algebraMap (ZMod 2) K (g j q)) (fun p j => if η p j then 1 else 0) W r c l
  simpa only [← rep] using e

#print axioms collapse_of_tests
end
end Harborth.BasePaper.Spoke.Cubic
