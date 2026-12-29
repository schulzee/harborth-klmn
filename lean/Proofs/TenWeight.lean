import TenWeightLow

/-! §11, after equation (weight). No differentiation of nonsquare
coefficients of the unknown is required. -/
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.BasePaper.Spoke.Seven Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2]

theorem weighted_columns (D : Data K 9 10) (J : Arr K) (r : Row)
    (ind : D.JointIndependent) (fit : Fits D J) (final : Final J)
    (T : Finset Col) (ht : T.card ≤ 2) (H : K → K → K → K)
    (R : Col → Tournament Row) (Q : Col → Tri K 9)
    (hq : ∀ i, Tri.Sym (Q i) ∧ Tri.Width 4 (Q i) ∧
      ∀ s y, eval J (D.u i) s (D.u i) y = (s+y)^2 * Tri.value (Q i) s y)
    (eq : ∑ i, lagWt D.u i ^ 2 * (weightPoly D.u T).eval (D.u i) * localSq D.x (R i) (Q i) =
      VV D r (fun u v y => (weightPoly D.u T).eval v * ((∑ i, D.x i) + y) * H u v y ^ 2))
    (low : ∀ F : Col → K → K → K,
      (∀ i s y, eval J (D.u i) s (D.u i) y = (s+y)*F i s y) →
      ∀ i p q, p ≤ 2 → q ≤ 2 → response (R i) D.x (F i) p q = 0) :
    ∀ i s y, eval J (D.u i) s (D.u i) y = 0 := by
  have clean := weighted_zero D r ind T ht H R Q
    (fun i => (hq i).1) (fun i => (hq i).2.1) eq
  have z (i) (hi : i ∉ T) (s y) : eval J (D.u i) s (D.u i) y = 0 := by
    rw [(hq i).2.2,clean i hi]
    simp [Tri.value]
  have hh := common_high D J fit final T ht z 5 (by decide)
  have hb := common_high D J fit final T ht z 4 (by decide)
  have first := fun i => fit.col_quotient (D.u i)
  unfold Tri.Quot at first
  choose F sym _ width fac using first
  have tests := low (fun i => Tri.value (F i)) fac
  have idx : SixColumn.Independent D.x := by
    intro v
    obtain ⟨δ,hx,_⟩ := ind v 0
    exact ⟨δ,hx⟩
  intro i s y
  have box := weight_narrow D J (F i) (sym i) (width i) (D.u i) (fac i) (hh _) (hb _)
  have e := column_detector D (R i) idx (F i) (sym i) box (tests i)
  exact (fac i s y).trans (by simp [e,Tri.value])

#print axioms weighted_columns
end
end Harborth.EvenStage.Ten
