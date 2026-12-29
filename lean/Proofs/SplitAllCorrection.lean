import SplitAllAdjugate
/-! Card 142. Correction can preserve any prescribed initial jet. -/
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial LinearMap Matrix
noncomputable section
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
set_option maxHeartbeats 2000000

theorem correction (A : Matrix J I K[X]) (d : I → ℕ)
    (bd : ∀ j i, (A j i).natDegree ≤ d i) (n : ℕ) (f : I → K[X])
    (resid : ∀ j, X^((∑ i,d i)+n) ∣ A.mulVec f j) :
    ∃ (h : K[X]) (w : I → K[X]), h.coeff 0 ≠ 0 ∧
      A *ᵥ (h • f - (X : K[X])^n • w) = 0 := by
  classical
  obtain ⟨r,u,v,_,iv,nz,Z,eq⟩ := minor (A.map inc)
  obtain ⟨R,ar⟩ := retract A u v Z eq
  let s := (A.submatrix u v).det
  have ne : s ≠ 0 := by
    intro z
    unfold s at z
    apply nz
    change (inc.mapMatrix (A.submatrix u v)).det = 0
    rw [← RingHom.map_det,z,map_zero]
  obtain ⟨h,fac,nd⟩ := s.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne 0
  simp only [map_zero,sub_zero] at fac nd
  let k := s.rootMultiplicity 0
  have lo : k ≤ ∑ i,d i := by
    have dv : X^k ∣ s := ⟨h,fac⟩
    have le := natDegree_le_of_dvd dv ne
    rw [natDegree_X_pow] at le
    exact le.trans (degree A u v iv d bd)
  have rem (j) : ∃ y : K[X], A.mulVec f j = X^k * (X^n*y) := by
    obtain ⟨y,e⟩ := (pow_dvd_pow (X : K[X]) (Nat.add_le_add_right lo n)).trans (resid j)
    exact ⟨y,by rw [e,pow_add,mul_assoc]⟩
  choose y hy using rem
  have res : A *ᵥ f = (X : K[X])^k • ((X : K[X])^n • y) := funext hy
  refine ⟨h,R *ᵥ y,fun z => nd (X_dvd_iff.mpr z),?_⟩
  have e : (X : K[X])^k • (A *ᵥ (h • f - (X : K[X])^n • (R *ᵥ y))) = 0 := by
    rw [mulVec_sub,mulVec_smul,smul_sub,smul_smul,← fac,
      ← mulVec_smul,← mulVec_smul,← mulVec_smul,← mulVec_smul,← res,
      mulVec_mulVec,mulVec_mulVec,ar,smul_mulVec,mulVec_smul,sub_self]
  exact (smul_eq_zero.mp e).resolve_left (pow_ne_zero _ X_ne_zero)
#print axioms correction
end
end Harborth.SplitAll.Trace
