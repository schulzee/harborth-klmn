import EvenScalarCriteria
import EvenStageDual
import PoleCoefficientsTwo
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Module
noncomputable section

theorem orth_dual {K : Type} [Field K] {m n : ℕ} {D : Data K m n}
    (ho : orthogonal D.matrix) : orthogonal D.transpose.matrix := by
  intro A C ha hc
  have e := ho (fun p i => A i p) (fun q j => C j q) ⟨ha.2,ha.1⟩ ⟨hc.2,hc.1⟩
  refine Eq.trans ?_ e
  unfold bil
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
    congrArg (A i p * ·) Finset.sum_comm

theorem adj_dual {K : Type} [Field K] {m n : ℕ} {D : Data K m n}
    (adj : Adjacency D.matrix) : Adjacency D.transpose.matrix := by
  intro b i j y
  rw [add_comm]
  exact adj i b y j

theorem along_dual {K : Type} [Field K] {m n : ℕ} (D : Data K m n)
    (r : Fin m) (t : Fin n) :
    (D.along (root r t)).transpose = D.transpose.along (root t r) := by
  have e : (fun i p j q => EvenStage.lift D.matrix (root r t) p i q j) =
      EvenStage.lift D.transpose.matrix (root t r) := by
    funext i p j q
    rw [lift_root,lift_root]
    change D.matrix p t q j - D.matrix r t q j + D.matrix r i q j =
      D.matrix r i q j - D.matrix r t q j + D.matrix p t q j
    abel
  simp only [Data.along,Data.transpose,Data.replaceLift] at e ⊢
  rw [e]

variable {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
variable (D : Data (Joint (2*a) (2*d)) (2*a) (2*d))
variable (hx : D.x = rows _ _) (hu : D.u = cols _ _)

include hx hu in
theorem independent_dual : (grid D.transpose hd ha).Independent := by
  intro v w
  obtain ⟨A,s,u⟩ := independent ha hd D hx hu w v
  exact ⟨A,u,s⟩

include hx in
theorem cols_dual : (grid D.transpose hd ha).IndependentCols := by
  obtain ⟨ι,h⟩ := Harborth.PoleCoefficients.rows_map (2*a) (2*d)
  exact ⟨ι,h.trans hx.symm⟩

variable {D} (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
variable (r : Fin (2*a)) (t : Fin (2*d))
local instance dualChar (m n : ℕ) : CharP (Joint m n) 2 := charP_genField_zmod2 (m+n)
include ho adj hx hu ha hd

theorem dimension_dual :
    finrank (Joint (2*a) (2*d)) (space D.transpose t r) ≤ b d a := by
  have := infinite_joint (d:=d) ha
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
  exact B.bound hd ha (independent_dual ha hd D hx hu) (bits D.transpose t r)

#print axioms dimension_dual
#print axioms along_dual
end
end Harborth.EvenScalar.Grid
