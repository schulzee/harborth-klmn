import SplitAllMinimal
import SplitAllEliminate

/-! The finite projected system has no hidden variables and keeps the original
column budget, including at a singular specialization. -/
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial LinearMap Matrix
noncomputable section
variable {K I H J : Type} [Field K] [Fintype I] [Fintype J] [Fintype H]
set_option maxHeartbeats 2200000

theorem regular [DecidableEq J] (B : Matrix J H K[X]) :
    ∃ (G : Matrix J J K[X]) (R : Matrix H J K[X]) (k : ℕ) (p : K[X]),
      p.coeff 0 ≠ 0 ∧ G * B = 0 ∧
      (X : K[X])^k • G = (X^k*p) • (1 : Matrix J J K[X]) - B * R := by
  obtain ⟨R,k,p,hp,eq,dv⟩ := minimal B
  choose m hm using dv
  let G := p • (1 : Matrix J J K[X]) - Matrix.of m
  have lift : (X : K[X])^k • G = (X^k*p) • (1 : Matrix J J K[X]) - B * R := by
    unfold G
    rw [smul_sub,smul_smul]
    congr 1
    apply Matrix.ext; intro i j
    exact (hm i j).symm
  refine ⟨G,R,k,p,hp,?_,lift⟩
  have e : (X : K[X])^k • (G * B) = 0 := by
    rw [← Matrix.smul_mul,lift,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,eq,sub_self]
  exact (smul_eq_zero.mp e).resolve_left (pow_ne_zero _ X_ne_zero)

lemma image_iff [DecidableEq J] (B : Matrix J H K[X]) (G : Matrix J J K[X])
    (R : Matrix H J K[X]) (k : ℕ) (p : K[X]) (hp : p.coeff 0 ≠ 0) (ann : G * B = 0)
    (lift : (X : K[X])^k • G = (X^k*p) • (1 : Matrix J J K[X]) - B * R)
    (y : J → Fr K) :
    G.map inc *ᵥ y = 0 ↔ ∃ z, B.map inc *ᵥ z + y = 0 := by
  have nz : inc (X^k*p) ≠ 0 := (map_ne_zero_iff _ inc_inj).mpr
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun z => hp (by simp [z])))
  constructor
  · intro h
    have e : inc ((X : K[X])^k) • G.map inc =
        inc (X^k*p) • (1 : Matrix J J (Fr K)) - B.map inc * R.map inc := by
      rw [← Matrix.map_mul]
      apply Matrix.ext
      intro i j
      have a := congrArg inc (congrArg (fun M => M i j) lift)
      by_cases ij : i = j <;> simpa [Matrix.one_apply,ij,map_mul,Matrix.mul_apply,map_sum] using a
    have s := congrArg (fun M : Matrix J J (Fr K) => M *ᵥ y) e
    rw [smul_mulVec,h,smul_zero,sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec] at s
    refine ⟨-((inc (X^k*p))⁻¹ • (R.map inc *ᵥ y)),?_⟩
    rw [mulVec_neg,mulVec_smul,← sub_eq_zero.mp s.symm,inv_smul_smul₀ nz,neg_add_cancel]
  rintro ⟨z,e⟩
  have a : G.map inc * B.map inc = 0 := by rw [← Matrix.map_mul,ann];simp
  rw [← neg_eq_of_add_eq_zero_right e,mulVec_neg,mulVec_mulVec,a,zero_mulVec,neg_zero]

theorem projected_test (B : Matrix J H K[X]) (A : Matrix J I K[X])
    (d : H ⊕ I → ℕ) (bd : ∀ j i, (fromCols B A j i).natDegree ≤ d i) :
    ∃ F : Matrix J I K[X],
      (∀ y, y ∈ solutions F ↔ ∃ z, B.map inc *ᵥ z + A.map inc *ᵥ y = 0) ∧
      ∀ x, finiteTest F (∑ i,d i) x ↔ x ∈ red (solutions F) := by
  classical
  obtain ⟨G,R,k,p,hp,ann,lift⟩ := regular B
  refine ⟨G*A,?_,after_elimination B A G R k p hp ann lift d bd⟩
  intro y
  change (G*A).map inc *ᵥ y = 0 ↔ _
  rw [Matrix.map_mul,← mulVec_mulVec]
  exact image_iff B G R k p hp ann lift _
#print axioms projected_test
end
end Harborth.SplitAll.Trace
