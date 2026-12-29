import SevenDivideDeriv
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Harborth.Paper2 Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 1600000

def weightPoly (u : Fin 8 → K) (T : Finset (Fin 8)) : K[X] :=
  if T.Nonempty then ∏ i ∈ T, (X + C (u i)) else X

lemma weightPoly_degree (u : Fin 8 → K) (T : Finset (Fin 8)) (ht : T.card ≤ 5) :
    (weightPoly u T).natDegree ≤ 5 := by
  unfold weightPoly
  split
  · exact (natDegree_prod_le T _).trans (by simpa)
  · simp

lemma weightPoly_zero [CharP K 2] (u : Fin 8 → K) (T : Finset (Fin 8)) (i) (hi : i ∈ T) :
    (weightPoly u T).eval (u i) = 0 := by
  rw [weightPoly,if_pos ⟨i,hi⟩,eval_prod]
  exact prod_eq_zero hi (by simp [CharTwo.add_self_eq_zero])

lemma frozen_prod {ι : Type} (δ : Velocity K) (S : Finset ι) (f : ι → K)
    (h : ∀ j ∈ S, δ (f j) = 0) : δ (∏ j ∈ S, f j) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [prod_insert hj,δ.leibniz,h j (mem_insert_self _ _),ih (fun k hk =>
      h k (mem_insert_of_mem hk))]
    simp

lemma frozen_pair {ι : Type} (δ ε : Velocity K) (S : Finset ι) (f : ι → K)
    (h : ∀ j ∈ S, ε (f j) = 0) (h' : ∀ j ∈ S, ε (δ (f j)) = 0) :
    ε (δ (∏ j ∈ S, f j)) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have k (i) (hi : i ∈ S) := h i (mem_insert_of_mem hi)
    rw [prod_insert hj,δ.leibniz,smul_eq_mul,smul_eq_mul,map_add,ε.leibniz,ε.leibniz,
      h j (mem_insert_self _ _),h' j (mem_insert_self _ _),frozen_prod ε S f k,
      ih k (fun i hi => h' i (mem_insert_of_mem hi))]
    simp

lemma partial_ne (u : Fin 8 → K) (ind : SixColumn.Independent u) (i : Fin 8)
    (δ : Velocity K) (hδ : ∀ j, δ (u j) = if j = i then 1 else 0)
    (T : Finset (Fin 8)) (hi : i ∉ T) (ht : T.Nonempty) :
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

lemma weightPoly_partial {u : Fin 8 → K} (ind : SixColumn.Independent u) (T : Finset (Fin 8))
    (i : Fin 8) (hi : i ∉ T) (δ : Velocity K) (hδ : ∀ j, δ (u j) = if j = i then 1 else 0) :
    δ ((weightPoly u T).eval (u i)) ≠ 0 := by
  unfold weightPoly
  split
  next h =>
    simp only [eval_prod,Polynomial.eval_add,eval_X,eval_C]
    exact partial_ne u ind i δ hδ T hi h
  next => simp [hδ]

lemma weightPoly_const {u : Fin 8 → K} (T : Finset (Fin 8)) (i : Fin 8) (δ : Velocity K)
    (hδ : δ (u i) = 0) (fixed : ∀ j ∈ T, δ (u j) = 0) :
    δ ((weightPoly u T).eval (u i)) = 0 := by
  unfold weightPoly
  split
  · simp only [eval_prod,Polynomial.eval_add,eval_X,eval_C]
    exact frozen_prod δ T _ (fun j hj => by rw [map_add,hδ,fixed j hj,add_zero])
  · simpa using hδ

def weight (u : Fin 8 → K) (T : Finset (Fin 8)) (i : Fin 8) :=
  lagWt u i ^ 2 * ((weightPoly u T).eval (u i) / u i ^ 2)

lemma weight_deriv [CharP K 2] (u : Fin 8 → K) (T : Finset (Fin 8)) (i : Fin 8) (δ : Velocity K) :
    δ (weight u T i) = lagWt u i ^ 2 * (u i ^ 2)⁻¹ * δ ((weightPoly u T).eval (u i)) := by
  simp only [weight,div_eq_mul_inv,δ.leibniz,deriv_square,δ.leibniz_inv,smul_eq_mul]
  ring

#print axioms weightPoly_partial
end
end Harborth.EvenStage.Eight
