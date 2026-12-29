import EightSwitchLift
import EightSwitchCorrected
import EightAgreementDefs
namespace Harborth.EvenStage.Eight
open Harborth.PoleCoefficients Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}
variable [CharP K 2] (D : Data K (2*m+1) 8) (η : Fin 8 → Fin (2*m+1) → Bool)
    (r : Fin (2*m+1)) (t : Fin 8)
    {J : Arr K m}

lemma correction_key (z : Fin (2*m+1) → K)
    (cap : ∀ i j k l, J i j k l ≠ 0 → Cap m i.val j.val k.val l.val)
    (p q k l : ℕ) (low : p+l ≤ m+3) :
    D.quad (correction t z) (fun u s v y => (u+v)*(s+y)*eval J u s v y*u^p*v^q*s^k*y^l) = 0 := by
  have e : (fun u s v y => (u+v)*(s+y)*eval J u s v y*u^p*v^q*s^k*y^l) =
      ∑ i, ∑ j, ∑ a, ∑ b, J i j a b • (fun u s v y =>
        (u+v)*(s+y)*mono (i.val+p) (a.val+k) (j.val+q) (b.val+l) u s v y : Func K) := by
    funext u s v y
    simp only [eval,OrderOne.Shift.val,mul_sum,sum_mul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mono,pow_add]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  rw [e]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases h : J i j a b = 0
  · rw [h,zero_mul]
  have hh := cap i j a b h
  unfold Cap at hh
  rw [correction_zero D _ _ _ _ _ _ (by omega),mul_zero]

theorem switch_fits (w : Fits (D.along (root r t)) J) :
    Fits ((switch D η).along (root r t)) J := by
  refine ⟨w.cap,w.alt,?_,?_⟩
  · intro p i q j ne h bit
    apply w.cross p i q j ne h
    change (switch D η).bit p i q j = true at bit
    change D.bit p i q j = true
    simpa [switch,h] using bit
  · intro c hc p q k l hp hq hk hl
    change (switch D η).quad (lift (switch D η).matrix (root r t))
      (fun u s v y => (u+v)*(s+y)*eval J u s v y*u^p*v^q*s^k*y^l) = 0
    rw [switch_quad D η r t _ (by intros; simp [CharTwo.add_self_eq_zero]),
      correction_key D t _ w.cap p q k l (by omega),add_zero]
    exact w.keys c hc p q k l hp hq hk hl

omit [CharP K 2] in
theorem switch_agreement (P : Poly K m) (h : Agreement D (fun a i j => D.bit r i a j) P) :
    ∃ η, Corrected (switch D η) r P := by
  obtain ⟨T,ht,d,c,b,ok⟩ := h
  exact correct_diagonal D r P T ht d c b ok

#print axioms switch_fits
#print axioms switch_agreement
end
end Harborth.EvenStage.Eight
