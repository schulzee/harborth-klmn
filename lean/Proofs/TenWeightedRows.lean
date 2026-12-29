import TenRowRoots
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.BasePaper.Spoke.Seven Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2]

theorem weighted_rows (D : Data K 9 10) (J : Arr K) (r : Row) (t : Col)
    (ind : D.JointIndependent) (fit : Basic D J) (final : Final J) (ng : NoG J)
    (T : Finset Row) (ht : T.card ≤ 5) (H : K → K → K → K)
    (R : Row → Tournament Col) (Q : Row → Tri K 10)
    (hq : ∀ i, Tri.Sym (Q i) ∧ Tri.Width 4 (Q i) ∧
      ∀ u v, eval J u (D.x i) v (D.x i) = (u+v)^2 * Tri.value (Q i) u v)
    (eq : ∑ a, lagrangeWeight D.x a ^ 2 * (Nine.weightPoly D.x T).eval (D.x a) *
      localSq D.u (R a) (Q a) =
      HH D r t (fun s v y => (Nine.weightPoly D.x T).eval y * H s v y ^ 2))
    (low : ∀ F : Row → K → K → K,
      (∀ i u v, eval J u (D.x i) v (D.x i) = (u+v)*F i u v) →
      ∀ i p q, p ≤ 3 → q ≤ 3 → response (R i) D.u (F i) p q = 0) :
    (∀ i u v, eval J u (D.x i) v (D.x i) = 0) ∧ (∀ s v, colStrip J 5 s v s = 0) := by
  have clean := Nine.weighted_zero ind r t T R Q H
    (fun i _ => ⟨(hq i).1,(hq i).2.1⟩) eq
  have z (i) (hi : i ∉ T) (u v) : eval J u (D.x i) v (D.x i) = 0 := by
    rw [(hq i).2.2,clean i hi]
    simp [Tri.value]
  have h := common_five D J fit final ng T ht z
  refine ⟨?_,h⟩
  have first := fun i => fit.row_bound (b:=5) (fun f g e l ne =>
    by by_contra bad; exact ne (ng f g e l (by omega))) (D.x i)
  unfold Tri.Quot at first
  choose F sym _ width fac using first
  have tests := low (fun i => Tri.value (F i)) fac
  intro i u v
  have box := narrow_row D J ng (F i) (sym i) (width i) (D.x i) (fac i) (h _)
  have e := row_detector D (R i) (joint_columns ind) (F i) (sym i) box (tests i)
  exact (fac i u v).trans (by simp [e,Tri.value])

theorem weighted_second (D : Data K 9 10) (J : Arr K) (r : Row) (t : Col)
    (ind : D.JointIndependent) (H : K → K → K)
    (R : Row → Tournament Col) (Q : Row → Tri K 10)
    (hq : ∀ i, Tri.Sym (Q i) ∧ Tri.Width 4 (Q i) ∧
      ∀ u v, eval J u (D.x i) v (D.x i) = (u+v)^2 * Tri.value (Q i) u v)
    (eq : ∑ a, lagrangeWeight D.x a ^ 2 * D.x a * localSq D.u (R a) (Q a) =
      HH D r t (fun s v y => y * H s v ^ 2)) :
    ∀ i u v, eval J u (D.x i) v (D.x i) = 0 := by
  have z := Nine.weighted_zero ind r t ∅ R Q (fun s v _ => H s v)
    (fun i _ => ⟨(hq i).1,(hq i).2.1⟩) (by simpa [Nine.weightPoly] using eq)
  intro i u v
  rw [(hq i).2.2,z i (by simp)]
  simp [Tri.value]

#print axioms weighted_rows
#print axioms weighted_second
end
end Harborth.EvenStage.Ten
