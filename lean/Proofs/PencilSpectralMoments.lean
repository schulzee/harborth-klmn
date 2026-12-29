import PencilMatrix
import Mathlib.LinearAlgebra.Vandermonde

namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
noncomputable section
variable {K : Type} [Field K] {a b c m n : ℕ}

abbrev O (n : ℕ) := Fin (2*n+1)
def up (i : Fin (m+1)) : O m := ⟨i.val,by omega⟩
def lo (i : Fin m) : O m := ⟨i.val,by omega⟩

lemma inv_mom {I : Type} [Fintype I] {u y : I → K} (hu : Function.Injective u)
    {J : Type} [Fintype J] {r : J → I} (hr : Function.Injective r)
    (hc : Fintype.card I = Fintype.card J + n)
    (h : ∀ d : Fin n, ∑ i, y i * u i ^ d.val = 0)
    (hz : ∀ i, y (r i) = 0) (x : I) : y x = 0 := by
  classical
  let U := {i : I // i ∉ Set.range r}
  have card : Fintype.card U = n := by
    unfold U
    rw [Fintype.card_subtype_compl,Set.card_range_of_injective hr,hc]
    omega
  let q : Fin n ≃ U := (Fintype.equivFinOfCardEq card).symm
  let f : Fin n → I := fun i => (q i).val
  have hf : Function.Injective f := Subtype.val_injective.comp q.injective
  have z : y ∘ f = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hu.comp hf)
    intro d
    refine (Fintype.sum_of_injective f hf _ (fun i => y i * u i ^ d.val) ?_
      (fun _ => rfl)).trans (h d)
    intro i hi
    by_cases hi' : i ∈ Set.range r
    · obtain ⟨j,rfl⟩ := hi'
      rw [hz,zero_mul]
    · obtain ⟨j,hj⟩ := q.surjective ⟨i,hi'⟩
      exact (hi ⟨j,congrArg Subtype.val hj⟩).elim
  by_cases hx : x ∈ Set.range r
  · obtain ⟨i,rfl⟩ := hx; exact hz i
  · obtain ⟨i,hi⟩ := q.surjective ⟨x,hx⟩
    simpa only [Function.comp_apply,f,hi,Pi.zero_apply] using congrFun z i

lemma moment_star {u y : O m ⊕ O n → K} (hu : Function.Injective u)
    (h : ∀ d : Fin (m+n+1), ∑ i, y i * u i ^ d.val = 0)
    (ha : ∀ i : Fin (m+1), y (.inl (up i)) = 0)
    (hb : ∀ j : Fin n, y (.inr (lo j)) = 0) (x) : y x = 0 := by
  apply inv_mom hu (r:=Sum.map (@up m) (@lo n)) _ _ h _ x
  · rintro (i|i) (j|j) he <;> simp [up,lo] at he <;> simp <;> exact Fin.ext he
  · simp [O]; omega
  · rintro (i|j)
    · exact ha i
    · exact hb j

abbrev Labels (K : Type) [Field K] (a b c : ℕ) := Nodes K (2*a+1) (2*b+1) (2*c+1)
abbrev E (a b c : ℕ) := Edge (2*a+1) (2*b+1) (2*c+1)

def Test (L : Labels K a b c) (y : E a b c → K) :=
  ∀ u : Mon a b c, cycle PL.first PL.lastV (fun e => μ L e * y e * ev L u e)

lemma stars {l m n : ℕ} {z : Edge l m n → K} (h : cycle PL.first PL.lastV z) :
    (∀ i, ∑ p, z (starA i p) = 0) ∧ (∀ j, ∑ p, z (starB j p) = 0) ∧
    (∀ k, ∑ p, z (starC k p) = 0) := by
  have aux {u v : ℕ} (f : Fin u → Fin v → K) (i : Fin u) :
      (∑ j, ∑ k, if j = i then f j k else 0) = ∑ k, f i k := by
    rw [Finset.sum_comm]; simp
  refine ⟨fun i => ?_,fun j => ?_,fun k => ?_⟩
  · simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,PL.first,PL.lastV,ends,starA,aux]
      using h (.inl i)
  · simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,PL.first,PL.lastV,ends,starB,aux,add_comm]
      using h (.inr (.inl j))
  · simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,PL.first,PL.lastV,ends,starC,aux]
      using h (.inr (.inr k))
end
end Harborth.BasePaper.Pencil.Spectrum
