import EvenScalarDual
import EvenScalarStrong
import EvenStageBinary
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Module
noncomputable section
variable {a d : ℕ} {K : Type} [Field K]
variable (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))

def Comparison :=
  finrank K ((D.along (root r t)).space a d 2 0) ≤ finrank K (space D r t)

variable {D r t} (ho : orthogonal D.matrix) {P : Pairing K (2*a) (2*d)} (hp : Path P)
include ho hp

theorem Comparison.any (h : Comparison D r t) :
    finrank K ((D.along P).space a d 2 0) ≤ finrank K (space D r t) := by
  unfold Data.along
  rw [Data.space_path 0 D ho hp (path_root r t)]
  exact h

theorem Comparison.zero (h : Comparison D r t) (z : space D r t = ⊥) :
    (D.along P).space a d 2 0 = ⊥ := by
  have e := h.any ho hp
  rw [z] at e
  apply Submodule.finrank_eq_zero.mp
  simpa using e

theorem Comparison.swap [CharP K 2] (h : Comparison D.transpose t r) :
    finrank K ((D.along P).space a d 2 0) ≤ finrank K (space D.transpose t r) := by
  unfold Data.along
  rw [Data.space_path 0 D ho hp (path_root r t)]
  change finrank K ((D.along (root r t)).space a d 2 0) ≤ _
  rw [Data.dimension_symmetry,along_dual]
  exact h

theorem Comparison.bot_swap [CharP K 2] (h : Comparison D.transpose t r)
    (z : space D.transpose t r = ⊥) : (D.along P).space a d 2 0 = ⊥ := by
  have e := Comparison.swap ho hp h
  rw [z] at e
  apply Submodule.finrank_eq_zero.mp
  simpa using e

omit ho hp in
theorem odd_of_even {E : Type} [Field E] [Algebra K E] [CharP K 2] [CharP E 2]
    (ha : 3 ≤ a) (hd : 3 ≤ d) (S : Data E (2*a+1) (2*d)) (p : Fin (2*a+1))
    (emb : Data.Embedded (S.remove p) D) (h : orthogonal (binary S.bit))
    {Q : Pairing E (2*a+1) (2*d)} (hq : Path Q) (hp : Path P)
    (z : (D.along P).space a d 2 0 = ⊥) : (S.along Q).space a d 2 1 = ⊥ := by
  have e := binary_deletion (by omega) (by omega) 2 S p D emb h hq hp
  rw [z] at e
  apply Submodule.finrank_eq_zero.mp
  simpa using e

#print axioms Comparison.swap
#print axioms odd_of_even
end
end Harborth.EvenScalar.Grid
