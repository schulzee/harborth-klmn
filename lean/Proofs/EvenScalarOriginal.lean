import EvenScalarSwitch
import EvenTranslateTwo
import EvenFieldShift
/-! #204. Transfer to the original order-two obstruction on either axis,
with arbitrary paths. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Module
open Harborth.EvenStage.OrderOne.Shift
noncomputable section
variable {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
variable {D : Data (Joint (2*a) (2*d)) (2*a) (2*d)}
variable (hx : D.x = rows _ _) (hu : D.u = cols _ _)
variable (r : Fin (2*a)) (t : Fin (2*d))
local instance origChar (m n : ℕ) : CharP (Joint m n) 2 := charP_genField_zmod2 (m+n)
include ha hd hx hu

theorem compare_original : Comparison D r t := by
  exact OrderOne.translation_two D hx hu ha hd r t

theorem compare_dual : Comparison D.transpose t r := by
  obtain ⟨φ,hx₁,hu₁⟩ := OrderOne.field_shift (2*a) (2*d) false
  obtain ⟨ψ,hx₂,hu₂⟩ := OrderOne.field_shift (2*a) (2*d) true
  apply rank_both D.transpose t r hd ha φ ψ
  · intro i; simp [Data.transpose,hu,hu₁,base,inc]
  · intro i; simp [Data.transpose,hx,hx₁,base,inc]
  · intro i; simp [Data.transpose,hu,hu₂,base,inc]
  · intro i; simp [Data.transpose,hx,hx₂,base,inc]

variable (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
variable {P : Pairing (Joint (2*a) (2*d)) (2*a) (2*d)} (hp : Path P)
include ho adj hp

theorem original_bound :
    finrank (Joint (2*a) (2*d)) ((D.along P).space a d 2 0) ≤ min (b a d) (b d a) := by
  let r : Fin (2*a) := ⟨0,by omega⟩
  let t : Fin (2*d) := ⟨0,by omega⟩
  exact le_min (((compare_original ha hd hx hu r t).any ho hp).trans
      (dimension_one_axis ha hd hx hu ho adj r t))
    ((Comparison.swap ho hp (compare_dual ha hd hx hu r t)).trans
      (dimension_dual ha hd hx hu ho adj r t))

theorem original_common
    (inj : ∀ J B, Supported a d J → (grid D ha hd).Equations (OrderOne.Pmask D r t)
      (comparison (D.tournaments adj)) J B → part a d J d = 0 ∧ part a d J (d+1) = 0) :
    (D.along P).space a d 2 0 = ⊥ :=
  (compare_original ha hd hx hu r t).zero ho hp (theorem_two ha hd hx hu ho adj r t inj)

theorem original_sparse {F : Mask (Joint (2*a) (2*d)) (2*a) (2*d)}
    (split : Split (OrderOne.Pmask D r t) F) (full : (grid D ha hd).Full F) :
    (D.along P).space a d 2 0 = ⊥ :=
  (compare_original ha hd hx hu r t).zero ho hp (theorem_six ha hd hx hu ho adj r t split full)

theorem original_swapped_sparse {F : Mask (Joint (2*a) (2*d)) (2*d) (2*a)}
    (split : Split (OrderOne.Pmask D.transpose t r) F) (full : (grid D.transpose hd ha).Full F) :
    (D.along P).space a d 2 0 = ⊥ := by
  have := infinite_joint (d:=d) ha
  apply Comparison.bot_swap ho hp (compare_dual ha hd hx hu r t)
  let G := grid D.transpose hd ha
  let B : G.Transfer (OrderOne.Pmask D.transpose t r) (OrderOne.Vmask D.transpose t)
      (D.transpose.tournaments (adj_dual adj))
      (finrank (Joint (2*a) (2*d)) (space D.transpose t r)) :=
    { W := space D.transpose t r
      dimension := le_rfl
      terms := fun J _ => iterate J
      start := fun _ _ => rfl
      stages := fun _ h => Solution.inputs hd ha (orth_dual ho) (adj_dual adj)
        (independent_dual ha hd D hx hu) (cols_dual ha hd D hx) h }
  exact Submodule.finrank_eq_zero.mp
    (B.sparse hd ha (independent_dual ha hd D hx hu) (bits D.transpose t r) split full)

#print axioms compare_dual
#print axioms original_bound
#print axioms original_common
#print axioms original_sparse
#print axioms original_swapped_sparse
end
end Harborth.EvenScalar.Grid
