import SplitAllCorrection
import Mathlib.Data.Matrix.ColumnRowPartitioned
/-! Precision after projection, measured on the original columns. -/
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial LinearMap Matrix
noncomputable section
variable {K I H J : Type} [Field K] [Fintype I] [Fintype J] [Fintype H] [DecidableEq J]
set_option maxHeartbeats 2200000

theorem after_elimination (B : Matrix J H K[X]) (A : Matrix J I K[X])
    (G : Matrix J J K[X]) (R : Matrix H J K[X]) (k : ℕ) (p : K[X])
    (hp : p.coeff 0 ≠ 0) (ann : G * B = 0)
    (lift : (X : K[X])^k • G = (X^k*p) • (1 : Matrix J J K[X]) - B * R)
    (d : H ⊕ I → ℕ) (bd : ∀ j i, (fromCols B A j i).natDegree ≤ d i) (x : I → K) :
    finiteTest (G*A) (∑ i,d i) x ↔ x ∈ red (solutions (G*A)) := by
  refine (finite_iff _ _).trans ⟨?_,to_jet _⟩
  rintro ⟨f,ef,hf⟩
  let z := Sum.elim (-(R *ᵥ (A *ᵥ f))) (((X : K[X])^k*p) • f)
  have eq : fromCols B A *ᵥ z = (X : K[X])^k • ((G*A) *ᵥ f) := by
    unfold z
    rw [fromCols_mulVec_sumElim,mulVec_neg,mulVec_smul,← mulVec_mulVec,
      ← smul_mulVec (X^k),lift,sub_mulVec,smul_mulVec,one_mulVec,mulVec_mulVec,
      sub_eq_neg_add]
  have resid (j) : X^((∑ i,d i)+(k+1)) ∣ (fromCols B A *ᵥ z) j := by
    rw [eq,Pi.smul_apply,smul_eq_mul,show (∑ i,d i)+(k+1) = k+((∑ i,d i)+1) by omega,pow_add]
    exact mul_dvd_mul_left _ (X_pow_dvd_iff.mpr fun l hl => hf j l (by omega))
  obtain ⟨h,w,hn,hw⟩ := correction _ d bd (k+1) z resid
  let y := (h*p) • f - (X : K[X]) • (w ∘ Sum.inr)
  have hy : (h • z - (X : K[X])^(k+1) • w) ∘ Sum.inr = (X : K[X])^k • y := by
    funext i
    simp only [Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,y,z,Sum.elim_inr,pow_succ]
    ring
  have exact_y : (G*A) *ᵥ y = 0 := by
    rw [fromCols_mulVec,hy] at hw
    have e := congrArg G.mulVec hw
    rw [mulVec_add,mulVec_mulVec,mulVec_mulVec,ann,zero_mulVec,zero_add,mulVec_zero,mulVec_smul] at e
    exact (smul_eq_zero.mp e).resolve_left (pow_ne_zero _ X_ne_zero)
  refine ⟨C ((h*p).coeff 0)⁻¹ • y,(exact_iff _ _).mpr (by rw [mulVec_smul,exact_y,smul_zero]),?_⟩
  intro i
  have mul0 (a b : K[X]) : (a*b).coeff 0 = a.coeff 0 * b.coeff 0 := map_mul constantCoeff a b
  simp only [y,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,coeff_C_zero,coeff_sub,mul0,ef,
    coeff_X_zero,zero_mul,sub_zero,inv_mul_cancel_left₀ (mul_ne_zero hn hp)]
#print axioms after_elimination
end
end Harborth.SplitAll.Trace
