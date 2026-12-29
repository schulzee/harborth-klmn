import TenDiscFits
import TenAffine
import TenIndep

namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset Discrepancy
noncomputable section

theorem CaseI.discrepancy {D : Data (Joint 9 10) 9 10} {r : Row} {t : Col} {J : Arr (Joint 9 10)}
    (cs : CaseI D r t J) (fin : Final J) (fit : Fits (D.along (root r t)) J)
    (hx : D.x = rows 9 10) (hu : D.u = cols 9 10) :
    ∃ T : Finset Col, T.card ≤ 2 ∧
    (∀ g k l : ℕ, g ≤ 2 → k ≤ 4 → l ≤ 2 →
      HH D r t (fun s v y => (weightPoly D.u T).eval v * colStrip J 5 s v y *
        v^g * (s^k*y^l+s^l*y^k)) = 0) ∧
    ∀ g k l : ℕ, g ≤ 4 → k ≤ 4 → l ≤ 2 →
      HH D r t (fun s v y => colStrip J 6 s v y * v^g * (s^k*y^l+s^l*y^k)) = 0 := by
  let _ := charP_genField_zmod2 (9+10)
  let _ : Infinite (Joint 9 10) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (Fin (9+10)) (ZMod 2)) (Joint 9 10))
  obtain ⟨ind,F,xf,ui⟩ := independent D hx hu
  obtain ⟨δ,Q,cap,hq,aux,link⟩ := cs
  have gauge := Nine.affine_output D r t δ (by omega) Q F xf ui ind aux
  have nz : Nine.co Q ≠ 0 := fun h => hq (funext fun i => funext fun j =>
    congrFun (congrFun h j) i)
  refine ⟨exceptional D (Nine.co Q),exceptional_card D _ nz,?_,?_⟩
  · apply disc D r t _ nz gauge F xf ui _ (fit.strip_box fin (.inl rfl))
    intro i b hi hb
    simpa only [pow_zero,mul_one] using fit.momD 0 i b (by decide) hi hb
  · apply discG D r t _ gauge _ (fit.strip_box fin (.inr rfl))
    intro s v y zero
    rcases link with ng|⟨_,eq⟩
    · unfold colStrip
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
        sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
      split
      · next hi => simp [ng i j k l hi]
      · rfl
    · exact (eq s v y).trans ((value_eq_root Q s v).trans zero)

#print axioms CaseI.discrepancy
end
end Harborth.EvenStage.Ten
