import PencilTransfer

/-! In the spoke degeneration, send a generic slope w to 1 + X (w + 1).
Evaluation at X = 1 retracts the substitution on the polynomial ring.
Hence the substitution extends to the entire rational function field. -/
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Polynomial
noncomputable section

def spokeLabels {l m n : ℕ} (v : V l m n) : (Field3 l m n)[X] :=
  match v with
  | .inl i => C ((generic l m n).s i)
  | .inr (.inl j) => C ((generic l m n).t j)
  | .inr (.inr k) => 1 + Polynomial.X * C ((generic l m n).w k + 1)

theorem spoke_field_map (l m n : ℕ) :
    ∃ φ : Field3 l m n →+* FractionRing (Field3 l m n)[X],
    (∀ i, φ ((generic l m n).s i) =
        algebraMap (Field3 l m n)[X] _ (C ((generic l m n).s i))) ∧
    (∀ j, φ ((generic l m n).t j) =
        algebraMap (Field3 l m n)[X] _ (C ((generic l m n).t j))) ∧
    (∀ k, φ ((generic l m n).w k) =
        algebraMap (Field3 l m n)[X] _ (1 + Polynomial.X * C ((generic l m n).w k + 1))) := by
  let := charTwo l m n
  let K := Field3 l m n
  let g : Ring3 l m n →+* K[X] :=
    MvPolynomial.eval₂Hom (C.comp ((algebraMap (Ring3 l m n) K).comp MvPolynomial.C)) spokeLabels
  have section_eq : (evalRingHom (1 : K)).comp g = algebraMap (Ring3 l m n) K := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g]
    · intro v
      rcases v with i | (j|k) <;> simp [g,spokeLabels,generic,gen,K]
      rw [add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have inj : Function.Injective g := by
    apply Function.Injective.of_comp (g := g) (f := evalRingHom (1 : K))
    change Function.Injective ((evalRingHom (1 : K)).comp g)
    rw [section_eq]
    exact IsFractionRing.injective _ _
  let u := (algebraMap K[X] (FractionRing K[X])).comp g
  have hi : Function.Injective u := (IsFractionRing.injective K[X] (FractionRing K[X])).comp inj
  have hg (v : V l m n) : g (MvPolynomial.X v) = spokeLabels v := by simp [g,K]
  refine ⟨IsFractionRing.lift hi,?_,?_,?_⟩
  all_goals
    intro i
    simp only [generic,gen,IsFractionRing.lift_algebraMap,u,RingHom.comp_apply,
      hg,spokeLabels]
    rfl

#print axioms spoke_field_map
end
end Harborth.BasePaper.Pencil
