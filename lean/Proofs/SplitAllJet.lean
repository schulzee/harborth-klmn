import SplitAllCollision
import Mathlib.LinearAlgebra.Matrix.Adjugate
/-! Card 142 (16). A polynomial residual of order D+1 can be corrected
without changing its constant coefficient, using any full-rank minor
of valuation at most D. -/
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial LinearMap Matrix
noncomputable section
variable {K I J : Type} [Field K] [Fintype I] {D : ℕ}
set_option maxHeartbeats 2000000

def jets (A : Matrix J I K[X]) (D : ℕ) (x : I → K) : Prop :=
  ∃ f : I → K[X], (∀ i, (f i).coeff 0 = x i) ∧
    ∀ j, ∀ l ≤ D, (A.mulVec f j).coeff l = 0

lemma exact_iff (A : Matrix J I K[X]) (f : I → K[X]) :
    (fun i => inc (f i)) ∈ solutions A ↔ A *ᵥ f = 0 := by
  unfold solutions;rw [mem_ker]
  constructor
  · intro h
    funext j
    apply inc_inj
    simp only [mulVec,dotProduct,map_sum,map_mul,Pi.zero_apply,map_zero]
    exact congrFun h j
  intro h
  funext j
  have e := congrArg inc (congrFun h j)
  simp only [mulVec,dotProduct,map_sum,map_mul,Pi.zero_apply,map_zero] at e
  exact e

lemma to_jet (A : Matrix J I K[X]) {x : I → K} (hx : x ∈ red (solutions A)) :
    jets A D x := by
  obtain ⟨f,h,e⟩ := hx
  exact ⟨f,e,by rw [(exact_iff A f).mp h];simp⟩

variable [Fintype J]
theorem correct (A : Matrix J I K[X]) (R : Matrix I J K[X]) (s : K[X])
    (eq : A * R * A = s • A) (bound : ¬ X^(D+1) ∣ s)
    (x : I → K) : jets A D x ↔ x ∈ red (solutions A) := by
  refine ⟨?_,to_jet A⟩
  rintro ⟨f,hf,jets⟩
  have nz : s ≠ 0 := by intro e;apply bound;rw [e];exact dvd_zero _
  obtain ⟨h,fac,nd⟩ := s.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz 0
  simp only [map_zero,sub_zero] at fac nd
  let k := s.rootMultiplicity 0
  have lo : k ≤ D := by
    by_contra bad
    apply bound
    exact fac.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow X (by omega : D+1 ≤ k)) _
  have ne : h.coeff 0 ≠ 0 := fun z => nd (X_dvd_iff.mpr z)
  have r (j) : ∃ y : K[X], A.mulVec f j = X^k * (X*y) := by
    obtain ⟨y,e⟩ := X_pow_dvd_iff.mpr (show ∀ l < k+1, (A.mulVec f j).coeff l = 0 from
      fun l lt => jets j l (by omega))
    exact ⟨y,by rw [e,pow_succ,mul_assoc]⟩
  choose y hy using r
  have res : A *ᵥ f = (X : K[X])^k • ((X : K[X]) • y) := funext hy
  let g := h • f - (X : K[X]) • (R *ᵥ y)
  have zero : A *ᵥ g = 0 := by
    have e : (X : K[X])^k • (A *ᵥ g) = 0 := by
      unfold g
      rw [mulVec_sub,mulVec_smul,smul_sub,smul_smul,← fac,
        ← mulVec_smul,← mulVec_smul,← mulVec_smul,← mulVec_smul,← res,
        mulVec_mulVec,mulVec_mulVec,eq,smul_mulVec,mulVec_smul,sub_self]
    exact (smul_eq_zero.mp e).resolve_left (pow_ne_zero _ X_ne_zero)
  refine ⟨C (h.coeff 0)⁻¹ • g,(exact_iff _ _).mpr (by rw [mulVec_smul,zero,smul_zero]),?_⟩
  intro i
  have mul0 (a b : K[X]) : (a*b).coeff 0 = a.coeff 0 * b.coeff 0 := map_mul constantCoeff a b
  simp only [g,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,coeff_C_zero,coeff_sub,mul0,hf,
    coeff_X_zero,zero_mul,sub_zero,inv_mul_cancel_left₀ ne]
#print axioms correct
end
end Harborth.SplitAll.Trace
