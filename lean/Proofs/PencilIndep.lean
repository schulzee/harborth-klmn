import PencilProjective
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.TripArc Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c i j k : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

def labels : V l m n → K := Sum.elim L.s (Sum.elim L.t L.w)

variable [Algebra (ZMod 2) K]

lemma invert_indep {ι : Type} [Fintype ι] {x y : ι → K}
    (hx : AlgebraicIndependent (ZMod 2) x)
    (hy : ∀ i, y i = x i ∨ y i = (x i)⁻¹) : AlgebraicIndependent (ZMod 2) y := by
  let f (s : Finset ι) := fun i => if i ∈ s then y i else x i
  suffices ∀ s, AlgebraicIndependent (ZMod 2) (f s) by simpa [f] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [f]
  | @insert i s hi ih =>
    rw [AlgebraicIndependent.iff_transcendental_adjoin_image i] at ih ⊢
    have eq : Set.EqOn (f (insert i s)) (f s) {i}ᶜ := by
      intro j hj
      have h : j ≠ i := hj
      simp [f,h]
    constructor
    · have e : (fun j : {j // j ≠ i} => f (insert i s) j.val) = fun j => f s j.val :=
        funext fun j => eq j.property
      rw [e]; exact ih.1
    · rw [Set.EqOn.image_eq eq]
      have h := ih.2
      rw [show f s i = x i by simp [f,hi]] at h
      rw [show f (insert i s) i = y i by simp [f]]
      rcases hy i with e|e
      · rw [e]; exact h
      · rw [e,Transcendental,IsAlgebraic.inv_iff]; exact h

lemma generic_indep (l m n : ℕ) : AlgebraicIndependent (ZMod 2) (labels (generic l m n)) := by
  let φ := IsScalarTower.toAlgHom (ZMod 2) (Ring3 l m n) (Field3 l m n)
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  have e : labels (generic l m n) = φ ∘ MvPolynomial.X := by
    funext v; rcases v with _|(_|_) <;> rfl
  rw [e]
  exact (MvPolynomial.algebraicIndependent_X _ _).map' inj

lemma field_map (h : AlgebraicIndependent (ZMod 2) (labels L)) :
    ∃ φ : Field3 l m n →+* K, ∀ v, φ (gen v) = labels L v := by
  let g : Ring3 l m n →+* K := (MvPolynomial.aeval (R:=ZMod 2) (labels L)).toRingHom
  have hi : Function.Injective g := h
  refine ⟨IsFractionRing.lift hi,fun v => ?_⟩
  rw [gen,IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X _ _

#print axioms field_map
#print axioms invert_indep
end
end Harborth.BasePaper.Pencil
