import EightWeight

namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Polynomial Finset
noncomputable section
variable {K : Type} [Field K]

def weightPoly (u : Fin 10 → K) (T : Finset (Fin 10)) : K[X] :=
  if T.Nonempty then ∏ i ∈ T, (X + C (u i)) else X

lemma weightPoly_degree (u : Fin 10 → K) (T : Finset (Fin 10)) (ht : T.card ≤ 2) :
    (weightPoly u T).natDegree ≤ 2 := by
  unfold weightPoly
  split
  · exact (natDegree_prod_le T _).trans (by simpa)
  · simp

lemma weightPoly_zero [CharP K 2] (u : Fin 10 → K) (T : Finset (Fin 10)) (i) (hi : i ∈ T) :
    (weightPoly u T).eval (u i) = 0 := by
  rw [weightPoly,if_pos ⟨i,hi⟩,eval_prod]
  exact prod_eq_zero hi (by simp [CharTwo.add_self_eq_zero])

lemma weightPoly_const {u : Fin 10 → K} (T : Finset (Fin 10)) (i : Fin 10) (δ : Velocity K)
    (hδ : δ (u i) = 0) (fixed : ∀ j ∈ T, δ (u j) = 0) :
    δ ((weightPoly u T).eval (u i)) = 0 := by
  unfold weightPoly
  split
  · simp only [eval_prod,Polynomial.eval_add,eval_X,eval_C]
    exact Eight.frozen_prod δ T _ (fun j hj => by rw [map_add,hδ,fixed j hj,add_zero])
  · simpa using hδ

lemma weightPoly_partial [CharP K 2] {u : Fin 10 → K} (hu : Function.Injective u)
    (T : Finset (Fin 10)) (ht : T.card ≤ 2) (i : Fin 10) (hi : i ∉ T)
    (δ : Velocity K) (hδ : ∀ j, δ (u j) = if j = i then 1 else 0) :
    δ ((weightPoly u T).eval (u i)) ≠ 0 := by
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with h|h|h
  · simp [weightPoly,card_eq_zero.mp h,hδ]
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    have ne : a ≠ i := by simpa [ne_comm] using hi
    simp [weightPoly,hδ,ne]
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp h
  have ne : a ≠ i ∧ b ≠ i := by simpa [ne_comm] using hi
  rw [weightPoly,if_pos (insert_nonempty _ _),prod_insert (by simp [ab]),prod_singleton,
    eval_mul,Polynomial.eval_add,Polynomial.eval_add,eval_X,eval_C,eval_C,δ.leibniz,map_add,
    map_add,hδ,hδ,hδ,if_pos rfl,if_neg ne.1,if_neg ne.2]
  simp only [add_zero,smul_eq_mul,mul_one]
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
  intro z; exact hu.ne ab (add_right_cancel (z.trans (CharTwo.add_self_eq_zero (u b)).symm))

#print axioms weightPoly_partial
end
end Harborth.EvenStage.Ten
