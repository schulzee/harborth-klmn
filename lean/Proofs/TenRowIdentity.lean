import TenRowLiftSquare
import TenSecondEnd

/-! The row lift can use D+(s+Y)P since the added term vanishes on
the diagonal. Its first row degree is only two. This eliminates the
vertical contribution before summing the remaining horizontal term. -/
namespace Harborth.EvenStage.Ten.RowLift
open Harborth.Paper1 Harborth.Paper2 Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] [CharP K 2] (D : Data K 9 10) {J : Arr K} (r : Row) (t : Col)
    (adj : Adjacency D.matrix) (ind : D.JointIndependent)
    (ng : NoG J) (tr : Data.RowTrace (a:=4) (d:=5) (G D r t) adj (eval J))
set_option maxHeartbeats 1200000

include ng tr ind in
lemma first_zero (fit : Fits (G D r t) J) (fin : Final J)
    (P : Fin 3 → Fin 3 → K) (eq : P 2 = cubic J) (T : Finset Row) (ht : T.card ≤ 5)
    (hz : HH D r t (fun s v y =>
      (s+y)*colStrip J 5 s v y*value P s v*(Nine.weightPoly D.x T).eval y) = 0) :
    ZeroRows D J ∧ (∀ s v, colStrip J 5 s v s = 0) := by
  have gz : colStrip J 6 = 0 := by funext s v y; exact g_zero ng s v y
  have low : tests D adj J := low_Z D r t adj fit gz tr
  obtain ⟨Q,hq⟩ := get_double D r t adj ind ng tr fit.basic
  refine weighted_rows (G D r t) J r t ind fit.basic fin ng T ht (colStrip J 5)
    (D.tournaments adj) Q hq ?_ low
  let M := fun s v y => colStrip J 5 s v y + (s+y)*value P s v
  let A := Nine.weightPoly D.x T
  have hm (s v) : M s v s = colStrip J 5 s v s := by simp [M,CharTwo.add_self_eq_zero]
  obtain ⟨C,e⟩ := xexpand fit fin P eq
  refine (local_eq D adj ng hq low A.eval M hm).trans
    ((first D r t adj (f Q) ng tr (double.fac D hq) fit T ht M C e).trans ?_)
  change HH D r t (fun s v y => colStrip J 5 s v y*(A.eval y*M s v y)) =
    HH D r t (fun s v y => A.eval y * colStrip J 5 s v y ^ 2)
  rw [← add_zero (HH _ _ _ (fun s v y => A.eval y * colStrip J 5 s v y ^ 2)),← hz]
  simp only [HH,← sum_add_distrib,A,M]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include ng tr ind in
lemma second_vanish (fit : Basic (G D r t) J) (lo : Low (G D r t) J)
    (U : Fin 3 → Fin 4 → K) (strip : ∀ s v y, colStrip J 5 s v y = qVal U s v) :
    ZeroRows D J := by
  have low : tests D adj J := fun F hF => (second_z (G D r t) adj tr lo F hF).1
  obtain ⟨Q,hq⟩ := get_double D r t adj ind ng tr fit
  refine weighted_second D J r t ind (qVal U) (D.tournaments adj) Q hq ?_
  refine (local_eq D adj ng hq low id (fun s v _ => qVal U s v)
    (fun s v => (strip s v s).symm)).trans
      ((second D r t adj (f Q) ng tr (double.fac D hq) U).trans ?_)
  change HH D r t (fun s v y => colStrip J 5 s v y*(y*qVal U s v)) = _
  simp only [strip]
  congr 1
  funext s v y
  ring

include ng tr in
lemma recover_base (z : ZeroRows D J) (q k l : ℕ) (hq : q ≤ 3) (hk : k ≤ 2) (hl : l ≤ 4) :
    HH D r t (fun s v y => colStrip J 5 s v y*s^k*v^q*y^l) = 0 := by
  rw [← basis_path D r t ng q k l hq hk]
  exact pair_zero (G D r t) tr z _ _ _ _ (by decide) (by omega) (by omega) hl

#print axioms first_zero
#print axioms second_vanish
end
end Harborth.EvenStage.Ten.RowLift
