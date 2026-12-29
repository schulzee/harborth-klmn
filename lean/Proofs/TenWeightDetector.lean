import TenWeightRow
import EvenStageDual

namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.BasePaper.Spoke.Seven Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2]

lemma weight_separate {u : Col → K} (hu : Function.Injective u) (ind : SixColumn.Independent u)
    (T : Finset Col) (ht : T.card ≤ 2) (r : Col → K)
    (eq : ∑ i, lagWt u i ^ 2 * (weightPoly u T).eval (u i) * r i ^ 2 = 0) :
    ∀ i ∉ T, r i = 0 := by
  intro i hi
  obtain ⟨δ,hδ⟩ := ind (fun j => if j = i then 1 else 0)
  have nw : lagWt u i ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero hu i
  have nt := weightPoly_partial hu T ht i hi δ hδ
  have e := congrArg δ eq
  simp only [map_sum,map_zero,δ.leibniz,deriv_square,mul_zero,zero_add,add_zero,smul_eq_mul] at e
  rw [sum_eq_single_of_mem i (mem_univ _)] at e
  · simpa [nw,nt] using e
  intro j _ ne
  rw [weightPoly_const T j δ (by simp [hδ,ne]) (fun k hk =>
    by simp [hδ,show k ≠ i from fun z => hi (z ▸ hk)]),mul_zero,mul_zero]

lemma fixed_weight (u : Col → K) (T : Finset Col) (i : Col)
    (δ : Velocity K) (h : ∀ j, δ (u j) = 0) (z : K) :
    δ (lagWt u i ^ 2 * (weightPoly u T).eval (u i) * z) =
      lagWt u i ^ 2 * (weightPoly u T).eval (u i) * δ z := by
  rw [δ.leibniz,δ.leibniz,deriv_square,weightPoly_const _ _ _ (h i) (fun j _ => h j),
    smul_zero,smul_zero,add_zero,smul_zero,add_zero,smul_eq_mul]

theorem weighted_zero (D : Data K 9 10) (r : Row) (ind : D.JointIndependent)
    (T : Finset Col) (ht : T.card ≤ 2) (H : K → K → K → K)
    (R : Col → Tournament Row) (Q : Col → Tri K 9)
    (sym : ∀ i, Tri.Sym (Q i)) (width : ∀ i, Tri.Width 4 (Q i))
    (eq : ∑ i, lagWt D.u i ^ 2 * (weightPoly D.u T).eval (D.u i) * localSq D.x (R i) (Q i) =
      VV D r (fun u v y => (weightPoly D.u T).eval v * ((∑ i, D.x i) + y) * H u v y ^ 2)) :
    ∀ i ∉ T, Q i = 0 := by
  have it : D.transpose.JointIndependent := by
    intro v w
    obtain ⟨δ,hx,hu⟩ := ind w v
    exact ⟨δ,hu,hx⟩
  intro i hi
  refine quotient_zero D.hx (joint_columns it) (R i) (sym i) (width i) (by decide) ?_
  intro p q hp hq
  obtain ⟨B⟩ := joint_axis it p q
  apply weight_separate D.hu (joint_columns ind) T ht (fun j => localResponse D.x (R j) (Q j) p q) _ i hi
  have e := congrArg (fun z => B.E (B.D z)) eq
  simp only [map_sum,vertical_deriv D B hp] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun j _ => ?_
  rw [fixed_weight D.u T j B.D B.offD,fixed_weight D.u T j B.E B.offE]
  exact congrArg (lagWt D.u j ^ 2 * (weightPoly D.u T).eval (D.u j) * ·)
    (ordered (D:=D.transpose) B (by omega) (by omega) (R j) (Q j)).symm

#print axioms weighted_zero
end
end Harborth.EvenStage.Ten
