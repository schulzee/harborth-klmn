import EightWeight
import EvenStageDual
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Harborth.Paper2 Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 1600000
open Harborth.BasePaper.Spoke.Seven
variable [CharP K 2]

lemma weight_separate {u : Fin 8 → K} (hu : Function.Injective u) (ind : SixColumn.Independent u)
    (T : Finset (Fin 8)) (r : Fin 8 → K) (eq : ∑ i, weight u T i * r i ^ 2 = 0) :
    ∀ i ∉ T, r i = 0 := by
  intro i hi
  obtain ⟨δ,hδ⟩ := ind (fun j => if j = i then 1 else 0)
  have nz : u i ≠ 0 := by
    intro e
    have t := hδ i
    simp [e] at t
  have nw : lagWt u i ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero hu i
  have nt := weightPoly_partial ind T i hi δ hδ
  have e := congrArg δ eq
  simp only [map_sum,map_zero,δ.leibniz,deriv_square,mul_zero,zero_add,smul_eq_mul,
    weight_deriv] at e
  rw [sum_eq_single_of_mem i (mem_univ _)] at e
  · simpa [nw,nz,nt] using e
  intro j _ ne
  rw [weightPoly_const T j δ (by simp [hδ,ne]) (fun k hk =>
    by simp [hδ,show k ≠ i from fun z => hi (z ▸ hk)]),mul_zero,mul_zero]

lemma fixed_weight (u : Fin 8 → K) (T : Finset (Fin 8)) (i : Fin 8)
    (δ : Velocity K) (h : ∀ j, δ (u j) = 0) (z : K) :
    δ (weight u T i * z) = weight u T i * δ z := by
  rw [δ.leibniz,weight_deriv,weightPoly_const _ _ _ (h i) (fun j _ => h j),
    mul_zero,smul_zero,add_zero,smul_eq_mul]
theorem weighted_zero (D : Data K (2*m+1) 8) (ind : D.JointIndependent) (T : Finset (Fin 8))
    (R : Fin 8 → Tournament (Fin (2*m+1))) (Q : Fin 8 → Tri K (2*m+1))
    (hq : ∀ i ∉ T, Tri.Sym (Q i) ∧ Tri.Width m (Q i))
    (eq : ∑ i, weight D.u T i * localSq D.x (R i) (Q i) = 0) :
    ∀ i ∉ T, Q i = 0 := by
  have it : D.transpose.JointIndependent := by
    intro v w
    obtain ⟨δ,hx,hu⟩ := ind w v
    exact ⟨δ,hu,hx⟩
  intro i hi
  refine quotient_zero D.hx (joint_columns it) (R i) (hq i hi).1 (hq i hi).2 (by omega) ?_
  intro p q hp hq'
  obtain ⟨B⟩ := joint_axis it p q
  apply weight_separate D.hu (joint_columns ind) T
    (fun j => localResponse D.x (R j) (Q j) p q) _ i hi
  have e := congrArg (fun z => B.E (B.D z)) eq
  simp only [map_sum,map_zero] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun j _ => ?_
  rw [fixed_weight D.u T j B.D B.offD,fixed_weight D.u T j B.E B.offE]
  exact congrArg (weight D.u T j * ·) (ordered (D:=D.transpose) B
    (by omega) (by omega) (R j) (Q j)).symm

#print axioms weighted_zero
end
end Harborth.EvenStage.Eight
