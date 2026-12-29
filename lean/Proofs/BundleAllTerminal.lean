import BundleAllArrays
import OddTwoReduction

namespace Harborth.EvenStage.BundleAll
open Harborth.PoleCoefficients Harborth.Paper1 Harborth.Paper2 Finset
open Harborth.EvenScalar.Grid.Odd OrderOne.Shift
noncomputable section
variable {a d L m n : ℕ} (D : Odd a d)

theorem row_terminal (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (ha : 2 ≤ a) (hd : 2 ≤ d) (hL : L < d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (r : Fin (2*a+1)) (t : Fin (2*d))
    (A : Array4 (FieldOf (2*a+1) (2*d)) m n) (alt : Alt4 A)
    (cap : EndCaps a d L A) (h : Conditions D r t L (value A)) : A = 0 := by
  let := OddTwo.infinite_field a d
  let _ := charP_genField_zmod2 (2*a+1+2*d)
  let K := FieldOf (2*a+1) (2*d)
  let G := D.along (root r t)
  let H : Harborth.EvenScalar.Grid K (2*a+1) (2*d) :=
    ⟨D.x,D.u,D.hx,D.hu,by omega,by omega⟩
  let R := fun p q j => D.matrix p t q j - D.matrix r t q j
  let C := fun i q j => D.matrix r i q j
  have sep (p i q j) : G.lift p i q j = R p q j + C i q j :=
    lift_root D.matrix r t p i q j
  have bin : Binary R := by
    intro p q j
    simp only [R,Data.matrix,CharTwo.sub_eq_add,CharTwo.add_sq]
    split_ifs <;> simp
  have ind : Independent H := by
    intro v w
    obtain ⟨δ,e⟩ := generic_velocity (n:=2*a+1+2*d) (Fin.addCases v w)
    refine ⟨δ,fun j => ?_,fun j => ?_⟩
    · simp [H,hx,EvenStage.rows,e]
    · simp [H,hu,EvenStage.cols,e]
  have keys := h.tiers D r t
  have cross : ZeroCross G (value A) := h.1
  have al : value A ∈ Alternating a d L 0 :=
    pairs_of_alt alt _ (fun i j k l z => Submodule.subset_span ⟨_,_,_,_,(cap i j k l z).1,rfl⟩)
  obtain ⟨U,dec⟩ := split_array hd alt cap
  have tests : Tests G (value A) a :=
    Wide.recover H G R C rfl rfl (path_root r t) (B:=D.matrix) rfl sep ind bin dec hd hL
      keys (fun _ => value A) (j:=0) rfl (by intros; omega) (by intros; omega)
  obtain ⟨φ,e⟩ := rows_map (2*a+1) (2*d)
  have gx : G.x = EvenStage.rows _ _ := hx
  have z := translated_zero G (columnTour G adj) (by omega) (by omega) φ (gx.trans e.symm)
    (axes_of_generic G hx hu) (gx.symm ▸ rows_independent (2*a+1) (2*d))
    (order_column G adj) ho adj (path_root r t) rfl (D.root_binary r t)
    al cross keys tests
  exact value_zero z

#print axioms row_terminal
end
end Harborth.EvenStage.BundleAll
