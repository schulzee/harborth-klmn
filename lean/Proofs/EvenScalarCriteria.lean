import EvenScalarGeneric
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Module
noncomputable section
variable {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
variable (D : Data (Joint (2*a) (2*d)) (2*a) (2*d))
variable (hx : D.x = rows _ _) (hu : D.u = cols _ _)
variable {D} (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
variable (r : Fin (2*a)) (t : Fin (2*d))
include ho adj hx hu
include ha hd
theorem trivial_of_zero (h : finrank (Joint (2*a) (2*d)) (space D r t) = 0) :
    space D r t = ⊥ := by
  have := Module.Finite.of_injective _ (theorem_eight ha hd hx hu ho adj r t)
  exact Submodule.finrank_eq_zero.mp h

theorem theorem_two
    (inj : ∀ J B, Supported a d J → (grid D ha hd).Equations (OrderOne.Pmask D r t)
      (comparison (D.tournaments adj)) J B → part a d J d = 0 ∧ part a d J (d+1) = 0) :
    space D r t = ⊥ := by
  have := infinite_joint (d := d) ha
  apply trivial_of_zero ha hd hx hu ho adj r t
  exact (transfer ha hd hx hu ho adj r t).common ha hd (independent ha hd D hx hu)
    (bits D r t) inj

theorem theorem_six {F : Mask (Joint (2*a) (2*d)) (2*a) (2*d)}
    (split : Split (OrderOne.Pmask D r t) F) (full : (grid D ha hd).Full F) :
    space D r t = ⊥ := by
  have := infinite_joint (d := d) ha
  apply trivial_of_zero ha hd hx hu ho adj r t
  exact (transfer ha hd hx hu ho adj r t).sparse ha hd (independent ha hd D hx hu)
    (bits D r t) split full

theorem counts {F : Mask (Joint (2*a) (2*d)) (2*a) (2*d)}
    (split : Split (OrderOne.Pmask D r t) F)
    (R : Finset (Fin (2*a))) (P : Fin (2*a) → Finset (Fin (2*a)))
    (C : Fin (2*a) → Fin (2*a) → Finset (Fin (2*d)))
    (nr : R.card ≤ a+1) (np : ∀ q, (P q).card ≤ a-3) (nc : ∀ i q, (C i q).card ≤ d+1)
    (cover : ∀ i q j, Changed F i q j → q ∈ R ∧ i ∈ P q ∧ j ∈ C i q) :
    space D r t = ⊥ :=
  theorem_six ha hd hx hu ho adj r t split
    (rank_of_counts D.hx D.hu _ R P C nr np nc cover)

theorem separable (split : Split (OrderOne.Pmask D r t) 0) : space D r t = ⊥ := by
  apply theorem_six ha hd hx hu ho adj r t split
  exact fun _ out _ i q j => out i q j (by simp [Changed])

#print axioms theorem_two
#print axioms theorem_six
#print axioms counts
#print axioms separable
end
end Harborth.EvenScalar.Grid
