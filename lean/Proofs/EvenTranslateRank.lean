import EvenTranslateCombination
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

open Module
abbrev Pos (m n : ℕ) := I m × I m × I n × I n
variable {ι : Type} [Fintype ι] (φ : K →+* Fr K) (A : ι → Array4 K m n)

def coordShift (p : Pos m n) : (ι → Fr K) →ₗ[Fr K] Fr K where
  toFun w := ∑ i, (∑ j, combination φ A w i j p.2.2.1 p.2.2.2 *
    inc (bin K j.val p.2.1.val)) * inc (bin K i.val p.1.val)
  map_add' := by
    intro x y
    simp only [combination,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [combination,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]

def coord (T : Submodule K (Array4 K m n)) (p : Pos m n) : T →ₗ[K] K where
  toFun v := v.val p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

set_option maxHeartbeats 1000000 in
lemma rank_action (S T : Submodule K (Array4 K m n))
    (top : ∀ {τ : Type} [Fintype τ] (B : τ → Array4 K m n), (∀ t, B t ∈ S) →
      ∀ (w : τ → Fr K) (P : Array4 K[X] m n),
        (∀ i j k l, inc (P i j k l) = combination φ B w i j k l) →
        ∀ N, (∀ i j k l, (action P i j k l).natDegree ≤ N) → extract (action P) N ∈ T) :
    finrank K S ≤ finrank K T := by
  classical
  let B := fun t => (finBasis K S t).val
  have ind : LinearIndependent K B := (finBasis K S).linearIndependent.map'
    S.subtype (Submodule.ker_subtype _)
  have claim : finrank (Fr K) (Fin (finrank K S) → Fr K) ≤ finrank K T := by
    apply coordinate_rank (coordShift φ B) (coord T)
    intro w hw
    obtain ⟨P,r,np,hp⟩ := clear_family _ (combination_ne φ B ind w hw)
    obtain ⟨N,ne,bd⟩ := max_coeff (action_ne np)
    have mem := top B (fun t => (finBasis K S t).property) (fun t => r * w t) P
      (by intro i j k l; simp only [hp,combination,Finset.mul_sum,mul_assoc]) N bd
    refine ⟨⟨_,mem⟩,?_,?_⟩
    · by_contra! h
      exact ne (funext fun i => funext fun j => funext fun k => funext fun l => h (i,j,k,l))
    · rintro ⟨i,j,k,l⟩ z
      have h : inc (action P i j k l) = r * coordShift φ B (i,j,k,l) w := by
        simp only [action,map_sum,map_mul,hp,coordShift,LinearMap.coe_mk,AddHom.coe_mk,
          Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [z,mul_zero] at h
      have e := inc_inj (h.trans (map_zero _).symm)
      change (action P i j k l).coeff N = 0
      rw [e,coeff_zero]
  simpa using claim
#print axioms rank_action

end
end Harborth.EvenStage.OrderOne.Shift
