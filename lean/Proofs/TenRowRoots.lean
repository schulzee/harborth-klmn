import TenSquareCols
import TenRowDouble
import TenColumnBase
import TenShape
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.BasePaper.Spoke.Seven Finset Polynomial
noncomputable section
variable {K : Type} [Field K]
variable (D : Data K 9 10) (J : Arr K)
set_option maxHeartbeats 1200000

lemma row_col_six (ng : NoG J) (s v y : K) : colStrip J 6 s v y = 0 := by
  unfold colStrip
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
    sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
  split
  next e => simp [ng i j k l e]
  rfl

lemma row_col_five (ng : NoG J) (s v y : K) :
    (∑ a, lagrangeWeight D.u a * D.u a ^ 4 * eval J (D.u a) s v y) = colStrip J 5 s v y := by
  rw [Square.col_next,row_col_six J ng,mul_zero,add_zero]

lemma common_five (fit : Basic D J) (final : Final J) (ng : NoG J)
    (T : Finset Row) (ht : T.card ≤ 5)
    (h : ∀ i ∉ T, ∀ u v, eval J u (D.x i) v (D.x i) = 0) :
    ∀ s v, colStrip J 5 s v s = 0 := by
  intro s v
  have low (s) (z : ∀ u v, eval J u s v s = 0) : colStrip J 5 s v s = 0 := by
    rw [← row_col_five D J ng]
    simp [z]
  let P := ∑ i, ∑ j, ∑ k, ∑ l, if i.val = 5 then
    C (J i j k l * v^j.val) * X^(k.val+l.val) else 0
  have ev (z : K) : P.eval z = colStrip J 5 z v z := by
    simp only [P,colStrip,eval_finsetSum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    split <;> simp [pow_add] ; ring
  have deg : P.natDegree ≤ 3 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
      natDegree_sum_le_of_forall_le _ _ fun k _ =>
      natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
    split
    next eq =>
      by_cases z : J i j k l = 0
      · simp [z]
      have g := (final i j k l z).2.2 eq
      have c := fit.cap i j k l z
      unfold Cap at c
      exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
    simp
  have z : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (D.hx.comp (Subtype.val_injective (p:=fun i => i ∈ Tᶜ)))
    · intro i
      exact (ev _).trans (low _ (h i (mem_compl.mp i.property)))
    simp only [Fintype.card_coe,Finset.card_compl,Row,Fintype.card_fin]
    omega
  rw [← ev,z,eval_zero]


lemma narrow_row (ng : NoG J) (F : Tri K 10) (sym : Tri.Sym F) (w : Tri.Width 5 F)
    (s : K) (fac : ∀ u v, eval J u s v s = (u+v) * Tri.value F u v)
    (h : ∀ v, colStrip J 5 s v s = 0) :
    SixColumn.Box D.u (fun i j => Tri.value F (D.u i) (D.u j)) 4 := by
  have single (j : Col) : SixColumn.Bound D.u
      (fun i => Tri.value F (D.u i) (D.u j)) 4 := by
    have start := (tri_box D.hu sym w).2 j
    intro k hk
    by_cases le : k ≤ 4
    · exact start k (by omega)
    have prev := start 4 (by decide)
    have strip := (row_col_five D J ng s (D.u j) s).trans (h _)
    rw [show k = 4+1 by omega]
    conv_lhs => rw [← add_zero (SixColumn.M _ _ _ _),← mul_zero (D.u j),← prev]
    rw [← strip]
    simp only [SixColumn.M,SixColumn.wt,fac,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
  exact ⟨fun i => by simp_rw [Tri.swap sym (D.u i)]; exact single i,single⟩

variable [CharP K 2]
lemma row_detector (R : Tournament Col) (ind : SixColumn.Independent D.u) (F : Tri K 10)
    (sym : Tri.Sym F) (small : SixColumn.Box D.u (fun i j => Tri.value F (D.u i) (D.u j)) 4)
    (low : ∀ p q, p ≤ 3 → q ≤ 3 → response R D.u (Tri.value F) p q = 0) : F = 0 := by
  have z := SixColumn.symmetric_square D.hu ind (entry_tour R) (by decide) small
    (fun i j => Tri.swap sym _ _) (by
      intro p q hp hq
      rw [← low p q (by omega) (by omega)]
      simp only [response,SixColumn.evenResponse,SixColumn.response,SixColumn.MM,
        SixColumn.M,entry,lagWt_eq_lagrangeWeight,SixColumn.wt,mul_sum,sum_mul,
        CharTwo.sub_eq_add]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  exact tri_zero D.hu (fun i j => congrFun (congrFun z i) j)


#print axioms common_five
#print axioms row_detector
end
end Harborth.EvenStage.Ten
