import TenDisc
import TenShape
import TenMoments
import EightGaugeAt

namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.EvenScalar Finset Discrepancy
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {r : Row} {t : Col} {J : Arr K}

lemma Fits.strip_box (fit : Fits D J) (cap : Final J) {f : ℕ} (hf : f = 5 ∨ f = 6) :
    Box (if f = 5 then 3 else 1) (8-f) (6-f) (colStrip J f) := by
  unfold colStrip
  apply Eight.gaugeBoxSum
  intro i
  apply Eight.gaugeBoxSum
  intro j
  apply Eight.gaugeBoxSum
  intro k
  apply Eight.gaugeBoxSum
  intro l
  by_cases h : i.val = f
  · simp only [if_pos h]
    by_cases nz : J i j k l = 0
    · simp only [nz,zero_mul]
      exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
    have h' := cap i j k l nz
    have z := fit.cap i j k l nz
    unfold Cap at z
    simpa only [mul_assoc] using
      (Box.konst (J i j k l)).mul (Box.powers k.val j.val l.val)
        (g:=if f = 5 then 3 else 1) (h:=8-f) (i:=6-f) (by split <;> omega) (by omega) (by omega)
  simp only [if_neg h]
  exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩

lemma value_eq_root (Q : Fin 2 → Fin 3 → K) (s v : K) :
    value Q s v = Discrepancy.root s (atCol (fun j i => Q i j) v) := by
  simp only [value,Fin.sum_univ_two,Discrepancy.root,atCol,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

#print axioms Fits.strip_box
end
end Harborth.EvenStage.Ten
