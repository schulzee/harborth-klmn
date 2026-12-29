import Mathlib

/-! Independent column and row labels in one characteristic-two field. -/
namespace Harborth.OrderFree

theorem independent_labels (ι : Type) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Algebra (ZMod 2) K)
      (w : ι → K), AlgebraicIndependent (ZMod 2) w := by
  let R := MvPolynomial ι (ZMod 2)
  let K := FractionRing R
  let φ : R →ₐ[ZMod 2] K := IsScalarTower.toAlgHom (ZMod 2) R K
  have h : Function.Injective φ := IsFractionRing.injective R K
  have ch : CharP K 2 := (RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2).mp inferInstance
  exact ⟨K,inferInstance,ch,inferInstance,φ ∘ MvPolynomial.X,
    (MvPolynomial.algebraicIndependent_X ι (ZMod 2)).map' h⟩

theorem exists_labels (N M : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Algebra (ZMod 2) K)
      (w : Fin N ⊕ Fin M → K), AlgebraicIndependent (ZMod 2) w :=
  independent_labels (Fin N ⊕ Fin M)

#print axioms exists_labels
end Harborth.OrderFree
