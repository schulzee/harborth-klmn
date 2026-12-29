import SplitAllRow
import SplitAllCol
import SplitAllPrepCert

/-! Card 129, Theorem 1. An arbitrary schedule of disjoint clusters,
with edits justified directly on the crossing arrays. -/
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.SplitAll OrderOne.Shift BundleAll
open Harborth.PoleCoefficients (Odd)
noncomputable section
variable {K : Type} [Field K] {a d L C T m n A u : ℕ}
set_option maxHeartbeats 2200000

def Check (D : Data K m n) (r : Fin m) (A p b α R t : ℕ) : Prop :=
  ∃ M : Fin m → Fin n → Fin n → K,
    (∀ z i j, M z i j = 0 ∨ M z i j = 1) ∧ FreeEdits D r A p b α M ∧
    Wide.Cover D.u D.x M (A-t) p b R

inductive Schedule (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
    (L : ℕ) : ℕ → ℕ → Prop
  | row {C T : ℕ} (ht : 2 ≤ T) (admit : C ≤ T)
      (pass : Check D r (d-1+C) (a-T-1) (d-T-2) (a-1+T) (d-1+T) T)
      (nextStep : Schedule D r t L C (T-1)) : Schedule D r t L C T
  | col {C T : ℕ} (hc : 1 ≤ C) (admit : T ≤ C+1)
      (pass : Check D.transpose t (a-1+T) (d-C-1) (a-C-2) (d-1+C) (a+C) C)
      (nextStep : Schedule D r t L (C-1) T) : Schedule D r t L C T
  | rows {C T : ℕ} (lc : C ≤ 4)
      (pass : ∀ u, 2 ≤ u → u ≤ T → u ≤ L → u+2 ≤ d →
        Check D r (if u = 2 then d-1 else d-1+C-u) (a-u-1) (d-u-2) (a-1+u) (d-1+u) 0) :
      Schedule D r t L C T
  | cols {C T : ℕ} (lt : T ≤ 5)
      (pass : ∀ u, 1 ≤ u → u ≤ C → u ≤ L → u+2 ≤ a →
        Check D.transpose t (if u = 1 then a-1 else a-1+T-u) (d-u-1) (a-u-2) (d-1+u) (a+u) 0) :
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
  induction plan with
  | row high admit pass _ ih =>
    obtain ⟨M,bit,free,cov⟩ := pass
    have sh : CanShift D.u D.x := by rw [hu,hx];exact row_shift _ _
    intro m n J
    exact Finish.row (ih hc (by omega)) high (by omega) (by omega) (by omega) admit
      (prep_cert ri sh (by omega) bit free cov)
  | col high admit pass _ ih =>
    obtain ⟨M,bit,free,cov⟩ := pass
    have sh : CanShift D.transpose.u D.transpose.x := by
      change CanShift D.x D.u;rw [hx,hu];exact col_shift _ _
    intro m n J
    exact Finish.col (ih (by omega) ht) high (by omega) (by omega) (by omega) admit
      (prep_cert ci sh (by omega) bit free cov)
  | rows low passes =>
    apply row_finish D hx hu ha hd la ld ho adj r t low
    intro u e f g h
    obtain ⟨M,bit,free,cov⟩ := passes u e f g h
    exact Wide.covered ri (by omega) bit free cov
  | cols low passes =>
    apply col_finish D hx hu ha hd la ld ho adj r t low
    intro u e f g h
    obtain ⟨M,bit,free,cov⟩ := passes u e f g h
    exact Wide.covered ci (by omega) bit free cov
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
end Harborth.EvenStage.Cluster
