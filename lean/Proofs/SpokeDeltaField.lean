import SpokeTransferClear
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000

abbrev Fr (K : Type) [Field K] := FractionRing K[X]
abbrev inc (K : Type) [Field K] : K[X] →+* Fr K := algebraMap _ _
abbrev cst (K : Type) [Field K] : K →+* Fr K := (inc K).comp C
abbrev δ (K : Type) [Field K] : Fr K := inc K X

lemma inc_inj : Function.Injective (inc K) := IsFractionRing.injective _ _
lemma δ_ne : δ K ≠ 0 := (map_ne_zero_iff _ inc_inj).mpr X_ne_zero

def reciprocal (K : Type) [Field K] := eval₂RingHom (cst K) (δ K)⁻¹

lemma reciprocal_inj : Function.Injective (reciprocal K) := by
  rw [injective_iff_map_eq_zero]
  intro P h
  have e (p : K[X]) : eval₂ (cst K) (δ K) p = inc K p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [eval₂_add,hp,hq,map_add]
    | monomial n x => rw [eval₂_monomial,← C_mul_X_pow_eq_monomial,map_mul,map_pow]; rfl
  let := invertibleOfNonzero (δ_ne (K:=K))
  have hz : eval₂ (cst K) (⅟(δ K)) P = 0 := by
    rw [invOf_eq_inv]; exact h
  have j := (eval₂_reverse_eq_zero_iff (cst K) (⅟(δ K)) P).mpr hz
  rw [invOf_invOf,e,map_eq_zero_iff _ inc_inj] at j
  simpa using j

def δlabels (v : Harborth.Upper.V l m n) : (Field3 l m n)[X] :=
  match v with
  | .inl i => C ((generic l m n).s i)
  | .inr (.inl j) => C ((generic l m n).t j) * X
  | .inr (.inr k) => C ((generic l m n).w k)

theorem delta_field_map (l m n : ℕ) :
    ∃ φ : Field3 l m n →+* FractionRing (Field3 l m n)[X],
    (∀ i, φ ((generic l m n).s i) =
        algebraMap (Field3 l m n)[X] _ (C ((generic l m n).s i))) ∧
    (∀ j, φ ((generic l m n).t j) =
        (δ _ * cst _ (((generic l m n).t j)⁻¹))⁻¹) ∧
    (∀ k, φ ((generic l m n).w k) =
        algebraMap (Field3 l m n)[X] _ (C ((generic l m n).w k))) := by
  let K := Field3 l m n
  let g : Ring3 l m n →+* K[X] :=
    MvPolynomial.eval₂Hom (C.comp ((algebraMap (Ring3 l m n) K).comp MvPolynomial.C)) δlabels
  have section_eq : (evalRingHom (1 : K)).comp g = algebraMap (Ring3 l m n) K := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g]
    · intro v
      rcases v with i | (j|k) <;> simp [g,δlabels,generic,gen,K]
  have inj : Function.Injective g := by
    apply Function.Injective.of_comp (g := g) (f := evalRingHom (1 : K))
    change Function.Injective ((evalRingHom (1 : K)).comp g)
    rw [section_eq]
    exact IsFractionRing.injective _ _
  let u := (reciprocal K).comp g
  have hi : Function.Injective u := reciprocal_inj.comp inj
  have hg (v : Harborth.Upper.V l m n) : g (MvPolynomial.X v) = δlabels v := by simp [g,K]
  have hr (P) : reciprocal K P = eval₂ (cst K) (δ K)⁻¹ P := rfl
  refine ⟨IsFractionRing.lift hi,?_,?_,?_⟩
  all_goals
    intro i
    simp only [generic,gen,IsFractionRing.lift_algebraMap,u,RingHom.comp_apply,
      hg,δlabels,hr,eval₂_mul,eval₂_C,eval₂_X,mul_inv_rev,inv_inv,map_inv₀]
    <;> rfl

#print axioms delta_field_map
end
end Harborth.BasePaper.Spoke.NoPole
