import EightWeight
namespace Harborth.EvenStage.Nine
open Harborth.Paper1 Harborth.Paper2 Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 1600000

def weightPoly (u : Fin 9 → K) (T : Finset (Fin 9)) : K[X] :=
  if T.Nonempty then ∏ i ∈ T, (X + C (u i)) else X

lemma weightPoly_degree (u : Fin 9 → K) (T : Finset (Fin 9)) (ht : T.card ≤ 5) :
    (weightPoly u T).natDegree ≤ 5 := by
  unfold weightPoly
  split
  · exact (natDegree_prod_le T _).trans (by simpa)
  · simp

lemma weightPoly_zero [CharP K 2] (u : Fin 9 → K) (T : Finset (Fin 9)) (i) (hi : i ∈ T) :
    (weightPoly u T).eval (u i) = 0 := by
  rw [weightPoly,if_pos ⟨i,hi⟩,eval_prod]
  exact prod_eq_zero hi (by simp [CharTwo.add_self_eq_zero])

open Eight in
lemma partial_ne (u : Fin 9 → K) (ind : SixColumn.Independent u) (i : Fin 9)
    (δ : Velocity K) (hδ : ∀ j, δ (u j) = if j = i then 1 else 0)
    (T : Finset (Fin 9)) (hi : i ∉ T) (ht : T.Nonempty) :
    δ (∏ j ∈ T, (u i + u j)) ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => simp at ht
  | insert j T hj ih =>
    have ij : i ≠ j := fun e => hi (e ▸ mem_insert_self _ _)
    have hi' : i ∉ T := fun e => hi (mem_insert_of_mem e)
    rw [prod_insert hj,δ.leibniz,map_add,hδ,hδ,if_pos rfl,if_neg ij.symm,add_zero,
      smul_eq_mul,smul_eq_mul,mul_one]
    by_cases nt : T.Nonempty
    · obtain ⟨ε,hε⟩ := ind (fun k => if k = j then 1 else 0)
      let f := fun k => u i + u k
      have e (k) (hk : k ∈ T) : ε (f k) = 0 := by
        simp [f,hε,ij,show k ≠ j from fun eq => hj (eq ▸ hk)]
      have e' (k) (hk : k ∈ T) : ε (δ (f k)) = 0 := by
        simp [f,hδ,show k ≠ i from fun eq => hi' (eq ▸ hk)]
      intro z
      have dz := congrArg ε z
      rw [map_add,ε.leibniz,frozen_pair δ ε T f e e',frozen_prod ε T f e,
        map_add,hε,hε,if_neg ij,if_pos rfl,map_zero] at dz
      exact ih hi' nt (by simpa [f] using dz)
    · simp [not_nonempty_iff_eq_empty.mp nt]

lemma weightPoly_partial {u : Fin 9 → K} (ind : SixColumn.Independent u) (T : Finset (Fin 9))
    (i : Fin 9) (hi : i ∉ T) (δ : Velocity K) (hδ : ∀ j, δ (u j) = if j = i then 1 else 0) :
    δ ((weightPoly u T).eval (u i)) ≠ 0 := by
  unfold weightPoly
  split
  next h =>
    simp only [eval_prod,Polynomial.eval_add,eval_X,eval_C]
    exact partial_ne u ind i δ hδ T hi h
  next => simp [hδ]

lemma weightPoly_const {u : Fin 9 → K} (T : Finset (Fin 9)) (i : Fin 9) (δ : Velocity K)
    (hδ : δ (u i) = 0) (fixed : ∀ j ∈ T, δ (u j) = 0) :
    δ ((weightPoly u T).eval (u i)) = 0 := by
  unfold weightPoly
  split
  · simp only [eval_prod,Polynomial.eval_add,eval_X,eval_C]
    exact Eight.frozen_prod δ T _ (fun j hj => by rw [map_add,hδ,fixed j hj,add_zero])
  · simpa using hδ

#print axioms weightPoly_partial
end
end Harborth.EvenStage.Nine
