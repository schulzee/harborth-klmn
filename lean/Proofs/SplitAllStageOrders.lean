import SplitAllStageSteps

/-! Card 129, Theorem 1. An arbitrary schedule of disjoint clusters,
with edits justified on the current arrays, including the previous shifts. -/
namespace Harborth.EvenStage.Cluster.Stage
open Harborth.Paper1 Harborth.Paper2 Harborth.SplitAll OrderOne.Shift BundleAll
open Harborth.PoleCoefficients (Odd)
noncomputable section
variable {K : Type} [Field K] {a d L C T m n A u : ℕ}
set_option maxHeartbeats 2200000

inductive Schedule (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
    (L : ℕ) : ℕ → ℕ → Prop
  | row {C T : ℕ} (ht : 2 ≤ T) (legal : C ≤ T)
      (pass : Test (fun J => Initial D r t L C T (switch J)) D r (d-1+C) (a-T-1) (d-T-2) (a-1+T) (d-1+T) T)
      (nextStep : Schedule D r t L C (T-1)) : Schedule D r t L C T
  | col {C T : ℕ} (hc : 1 ≤ C) (legal : T ≤ C+1)
      (pass : Test (Initial D r t L C T) D.transpose t (a-1+T) (d-C-1) (a-C-2) (d-1+C) (a+C) C)
      (nextStep : Schedule D r t L (C-1) T) : Schedule D r t L C T
  | rows {C T : ℕ} (lc : C ≤ 4)
      (pass : ∀ u, 2 ≤ u → u ≤ T → u ≤ L → u+2 ≤ d →
        Test (AtRow D r t L C T u) D r (if u = 2 then d-1 else d-1+C-u) (a-u-1) (d-u-2) (a-1+u) (d-1+u) 0) :
      Schedule D r t L C T
  | cols {C T : ℕ} (lt : T ≤ 5)
      (pass : ∀ u, 1 ≤ u → u ≤ C → u ≤ L → u+2 ≤ a →
        Test (AtCol D r t L C T u) D.transpose t (if u = 1 then a-1 else a-1+T-u) (d-u-1) (a-u-2) (d-1+u) (a+u) 0) :
      Schedule D r t L C T
  | emptyRows {C T : ℕ} (ht : T ≤ 1) : Schedule D r t L C T
  | emptyCols {T : ℕ} : Schedule D r t L 0 T

variable (D : Odd a d) (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (la : L < a) (ld : L < d) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (r : Fin (2*a+1)) (t : Fin (2*d))
include hx hu la ld ho adj

theorem schedule_finish (ha : 3 ≤ a) (hd : 3 ≤ d)
    (plan : Schedule D r t L C T) (hc : C ≤ min L (a-2)) (ht : T ≤ min L (d-2)) :
    Finish D r t L C T := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  let := OddTwo.infinite_field a d
  have ri : Independent D.u D.x := by rw [hx,hu];exact row_indep _ _
  have ci : Independent D.transpose.u D.transpose.x := by
    change Independent D.x D.u;rw [hx,hu];exact col_indep _ _
  have sr : CanShift D.u D.x := by rw [hu,hx];exact row_shift _ _
  have sc : CanShift D.transpose.u D.transpose.x := by
    change CanShift D.x D.u;rw [hx,hu];exact col_shift _ _
  induction plan with
  | row high legal pass _ ih =>
    intro m n J alt cond s lim
    apply ih hc (by omega) alt cond s
    exact move_row cond s lim high (by omega) (by omega) (by omega) legal
      (pass.pass ri sr (by omega) ⟨alt,cond,s,lim⟩)
  | col high legal pass _ ih =>
    intro m n J alt cond s lim
    apply ih (by omega) ht alt cond s
    exact move_col cond s lim high (by omega) (by omega) (by omega) legal
      (pass.pass ci sc (by omega) ⟨alt,cond,s,lim⟩)
  | rows low passes =>
    apply row_finish D hx hu ha hd la ld ho adj r t low
    intro u e f g h m n J mem
    exact (passes u e f g h).pass ri sr (by omega) mem
  | cols low passes =>
    apply col_finish D hx hu ha hd la ld ho adj r t low
    intro u e f g h m n J mem
    exact (passes u e f g h).pass ci sc (by omega) mem
  | emptyRows low => intro m n J; exact empty_row D hx hu ha hd ld ho adj r t low
  | emptyCols => intro m n J; exact empty_col D hx hu ha hd la ld ho adj r t

theorem every_order (ha : 2 ≤ a) (hd : 2 ≤ d) (pos : 0 < L)
    {P : Pairing (Joint (2*a+1) (2*d)) (2*a+1) (2*d)} (hp : Path P)
    (plan : Schedule D r t L (min L (a-2)) (min L (d-2))) :
    (D.along P).space a d L 1 = ⊥ := by
  by_cases small : L ≤ 1
  · apply eq_bot_iff.mpr
    intro J mem
    apply PoleCoefficients.low_is_zero D hx hu ha hd ld ho adj hp J mem
    intro z nz
    exact ⟨by have := z.1.1.2.isLt;omega,by have := z.1.2.2.isLt;omega⟩
  exact schedule_zero D (by omega) (by omega) ho r t pos hp
    (schedule_finish D hx hu la ld ho adj r t (by omega) (by omega) plan le_rfl le_rfl)

#print axioms every_order
end
end Harborth.EvenStage.Cluster.Stage
