import TenFirstStrip
import TenShape
import TenWeightDetector

/-! §11, the high row strips vanish everywhere on the common column,
by degree six and eight clean columns. -/
namespace Harborth.EvenStage.Ten
open Harborth.ParallelSmallOdd Finset Polynomial
noncomputable section
variable {K : Type} [Field K]
variable (D : Data K 9 10) (J : Arr K)

include D
lemma row_strip_zero (u : K) (h : ∀ s y, eval J u s u y = 0)
    (e : Fin 6) (y : K) : rowStrip J e.val u u y = 0 := by
  refine series_inj D.hx (by decide : 6 ≤ 9) (c:=fun k => rowStrip J k.val u u y) ?_ e
  intro i
  rw [← row_series,h]

lemma common_strip (T : Finset Col) (ht : T.card ≤ 2)
    (h : ∀ i ∉ T, ∀ s y, eval J (D.u i) s (D.u i) y = 0) (e : Fin 6)
    (cap : ∀ i j k l, J i j k l ≠ 0 → k.val = e.val → i.val + j.val ≤ 6) :
    ∀ u y, rowStrip J e.val u u y = 0 := by
  intro u y
  let P := ∑ i, ∑ j, ∑ k, ∑ l, if k.val = e.val then
    C (J i j k l * y^l.val) * X^(i.val+j.val) else 0
  have ev (v : K) : P.eval v = rowStrip J e.val v v y := by
    simp only [P,rowStrip,eval_finsetSum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    split <;> simp [pow_add] ; ring
  have deg : P.natDegree ≤ 6 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
      natDegree_sum_le_of_forall_le _ _ fun k _ =>
      natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
    split
    next eq =>
      by_cases z : J i j k l = 0
      · simp [z]
      exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (cap i j k l z eq))
    simp
  have z : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (D.hu.comp (Subtype.val_injective (p:=fun i => i ∈ Tᶜ)))
    · intro i
      exact (ev _).trans (row_strip_zero D J _ (h i (mem_compl.mp i.property)) e y)
    simp only [Fintype.card_coe,Finset.card_compl,Col,Fintype.card_fin]
    omega
  rw [← ev,z,eval_zero]

lemma second_strip (h : ∀ i s y, eval J (D.u i) s (D.u i) y = 0)
    (cap : ∀ i j k l, J i j k l ≠ 0 → k.val = 5 → i.val ≤ 3 ∧ j.val = 0) :
    ∀ u v y, rowStrip J 5 u v y = 0 := by
  intro u v y
  have z := common_strip D J ∅ (by simp) (fun i _ => h i) 5
    (fun i j k l ne eq => by
      have := cap i j k l ne eq
      omega) u y
  change rowStrip J 5 u u y = 0 at z
  rw [← z,rowStrip,rowStrip]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split
  next eq =>
    by_cases ne : J i j k l = 0
    · simp [ne]
    rw [(cap i j k l ne eq).2,pow_zero,pow_zero]
  rfl

#print axioms common_strip
#print axioms second_strip
end
end Harborth.EvenStage.Ten
