import FiveConvexDeltaV
namespace Harborth.BasePaper.Spoke.FiveConvex
open Harborth.ParallelSmallOdd Pencil Coupled NoPole Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {a d h n : ℕ}
set_option maxHeartbeats 3000000

open Polynomial
variable {l m : ℕ}
def rowLabels (v : Harborth.Upper.V l m n) : (Field3 l m n)[X] :=
  match v with
  | .inl i => C ((generic l m n).s i) * X
  | .inr (.inl j) => C ((generic l m n).t j)
  | .inr (.inr k) => C ((generic l m n).w k)

theorem row_field_map (l m n : ℕ) :
    ∃ φ : Field3 l m n →+* FractionRing (Field3 l m n)[X],
    (∀ i, φ ((generic l m n).s i) =
        (δ _ * cst _ (((generic l m n).s i)⁻¹))⁻¹) ∧
    (∀ j, φ ((generic l m n).t j) =
        cst _ ((generic l m n).t j)) ∧
    (∀ k, φ ((generic l m n).w k) =
        algebraMap (Field3 l m n)[X] _ (C ((generic l m n).w k))) := by
  let K := Field3 l m n
  let g : Ring3 l m n →+* K[X] :=
    MvPolynomial.eval₂Hom (C.comp ((algebraMap (Ring3 l m n) K).comp MvPolynomial.C)) rowLabels
  have section_eq : (evalRingHom (1 : K)).comp g = algebraMap (Ring3 l m n) K := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g]
    · intro v
      rcases v with i | (j|k) <;> simp [g,rowLabels,generic,gen,K]
  have inj : Function.Injective g := by
    apply Function.Injective.of_comp (g := g) (f := evalRingHom (1 : K))
    change Function.Injective ((evalRingHom (1 : K)).comp g)
    rw [section_eq]
    exact IsFractionRing.injective _ _
  let u := (reciprocal K).comp g
  have hi : Function.Injective u := reciprocal_inj.comp inj
  have hg (v : Harborth.Upper.V l m n) : g (MvPolynomial.X v) = rowLabels v := by simp [g,K]
  have hr (P) : reciprocal K P = eval₂ (cst K) (δ K)⁻¹ P := rfl
  refine ⟨IsFractionRing.lift hi,?_,?_,?_⟩
  all_goals
    intro i
    simp only [generic,gen,IsFractionRing.lift_algebraMap,u,RingHom.comp_apply,
      hg,rowLabels,hr,eval₂_mul,eval₂_C,eval₂_X,mul_inv_rev,inv_inv,map_inv₀]
    rfl

#print axioms row_field_map

lemma unique_red {A : Fr K} {x y : K} (hx : Red A x) (hy : Red A y) : x = y := by
  obtain ⟨P,Q,hQ,u,v⟩ := hx
  obtain ⟨R,S,hS,w,z⟩ := hy
  have e : P*S = R*Q := by
    apply inc_inj
    rw [map_mul,map_mul,← u,← w]; ring
  have eq := congrArg (eval (0:K)) e
  simp only [eval_mul,v,z] at eq
  exact mul_right_cancel₀ (mul_ne_zero hQ hS) (by linear_combination eq)
end
end Harborth.BasePaper.Spoke.FiveConvex
