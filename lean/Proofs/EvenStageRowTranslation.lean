import EvenStageInversion
/-! Translate the row labels in the projective field by a fresh
indeterminate. The column labels and centres stay fixed. -/
namespace Harborth.BasePaper.Spoke
open Harborth.Upper Pencil Polynomial NoPole
noncomputable section
variable {l m n : ℕ}
def translateRow (v : V l m n) : (Field3 l m n)[X] :=
  match v with
  | .inl i => C ((generic l m n).s i) + Polynomial.X
  | .inr (.inl j) => C ((generic l m n).t j)
  | .inr (.inr k) => C ((generic l m n).w k)

theorem row_translate_field (l m n : ℕ) :
    ∃ φ : Field3 l m n →+* Fr (Field3 l m n),
      ∀ v, φ (gen v) = inc _ (translateRow v) := by
  let K := Field3 l m n
  let g : Ring3 l m n →+* K[X] :=
    MvPolynomial.eval₂Hom (C.comp ((algebraMap (Ring3 l m n) K).comp MvPolynomial.C)) translateRow
  have section_eq : (evalRingHom (0 : K)).comp g = algebraMap (Ring3 l m n) K := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g]
    · intro v
      rcases v with i | (j|k) <;> simp [g,translateRow,generic,gen,K]
  have inj : Function.Injective g := by
    apply Function.Injective.of_comp (g := g) (f := evalRingHom (0 : K))
    change Function.Injective ((evalRingHom (0 : K)).comp g)
    rw [section_eq]
    exact IsFractionRing.injective _ _
  let u := (inc K).comp g
  have hi : Function.Injective u := inc_inj.comp inj
  refine ⟨IsFractionRing.lift hi,fun v => ?_⟩
  rw [gen,IsFractionRing.lift_algebraMap]
  simp [u,g,K]

theorem row_translation_map (a d h : ℕ) :
    ∃ φ : Base a d h →+* Fr (Base a d h),
    (∀ i, φ ((grid a d h).s i) = cst _ ((grid a d h).s i) + δ _) ∧
    (∀ j, φ ((grid a d h).t j) = cst _ ((grid a d h).t j)) := by
  obtain ⟨φ,hφ⟩ := row_translate_field (2*a+1) (2*d) (2*h+1)
  refine ⟨φ,?_,?_⟩
  · intro i
    simp only [grid,termGrid,generic,hφ,translateRow,map_add]
    rfl
  · intro j
    simp only [grid,termGrid,generic,hφ,translateRow]
    rfl

#print axioms row_translation_map
end
end Harborth.BasePaper.Spoke
