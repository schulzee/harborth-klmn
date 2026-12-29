import SpokeOneExclusion
import SpokeZero
import PencilTransfer

/-! Projective Condition I for three horizontal terminals. The case h = 0
    also follows since no pair can then have a strictly low radial degree. -/
namespace Harborth.BasePaper.Spoke
open Harborth.BasePaper.Pencil

theorem one_valid (d h : ℕ) (hd : 0 < d) : Valid 3 (2*d) (2*h+1) 1 d h := by
  intro D
  by_contra bad
  obtain ⟨K,field,char,inf,G,z,hz,F,H,L⟩ := leading_of_failure D bad
  exact One.exclusion G D hd hz F H L

theorem one_condition (d h : ℕ) (hd : 0 < d) : ConditionI 3 (2*d) (2*h+1) :=
  (condition_iff 1 h d).mpr (one_valid d h hd).bc

#print axioms one_valid
#print axioms one_condition
end Harborth.BasePaper.Spoke
