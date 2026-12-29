import OddTwoShift
import OddTwoTrace
import EvenStageSpoke
namespace Harborth.EvenStage.OddTwo
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {a d : ℕ}

theorem independent (D : Data (Joint (2*a+1) (2*d)) (2*a+1) (2*d))
    (hx : D.x = rows _ _) (hu : D.u = cols _ _) : D.JointIndependent := by
  intro v w
  obtain ⟨A,h⟩ := generic_velocity (n:=2*a+1+2*d) (Fin.addCases v w)
  rw [hx,hu]
  exact ⟨A,fun j => by simp [rows,h],fun j => by simp [cols,h]⟩

theorem infinite_field (a d : ℕ) : Infinite (Joint (2*a+1) (2*d)) := by
  have : Nonempty (Fin (2*a+1+2*d)) := ⟨⟨0,by omega⟩⟩
  exact Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (Fin (2*a+1+2*d)) (ZMod 2)) (Joint (2*a+1) (2*d)))

theorem reduce (D : Data (Joint (2*a+1) (2*d)) (2*a+1) (2*d))
    (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    (r : Fin (2*a+1)) (t : Fin (2*d))
    {P : Pairing (Joint (2*a+1) (2*d)) (2*a+1) (2*d)} (hp : Path P)
    (close : orthogonal D.matrix → Adjacency D.matrix → D.JointIndependent →
      ∀ J, Fits (D.along (root r t)) J → J = 0) : (D.along P).space a d 2 1 = ⊥ := by
  let := charP_genField_zmod2 ((2*a+1)+2*d)
  have wo := weighted D ho r t
  have wa := weighted_adj D adj
  have eq : (D.along P).space a d 2 1 = (D.along (root r t)).space a d 2 1 :=
    Data.space_path (a:=a) (d:=d) 1 D wo hp (path_root r t)
  rw [eq]
  apply eq_bot_iff.mpr
  intro J mem
  change J = 0
  by_contra ne
  obtain ⟨A,nz,fit⟩ := translation D hx hu r t mem ne
  exact nz (close wo wa (independent D hx hu) A fit)

#print axioms reduce
end
end Harborth.EvenStage.OddTwo
