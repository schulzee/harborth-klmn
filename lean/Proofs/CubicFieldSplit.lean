import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Algebra.MvPolynomial.Equiv
import FamilyCubic

/-! Split the indeterminates into a coefficient field and outer nodes.
The coefficient field is localized inside the outer fraction field. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Polynomial
noncomputable section
variable {R S L : Type} [CommRing R] [IsDomain R] [CommRing S] [Field L]
set_option maxHeartbeats 1300000

omit [IsDomain R] in
lemma localized (M : Submonoid R) (hM : M ≤ nonZeroDivisors R)
    [Algebra R S] [IsLocalization M S] [Algebra R L] [IsFractionRing R L] :
    ∃ _ : Algebra S L, IsFractionRing S L ∧
      ∀ p : R, algebraMap S L (algebraMap R S p) = algebraMap R L p := by
  have hu : ∀ p : M, IsUnit (algebraMap R L p) := fun p =>
    IsLocalization.map_units L (⟨p,hM p.2⟩ : nonZeroDivisors R)
  let f : S →+* L := IsLocalization.lift hu
  let : Algebra S L := f.toAlgebra
  have e (p : R) : algebraMap S L (algebraMap R S p) = algebraMap R L p :=
    IsLocalization.lift_eq hu p
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq (fun p => (e p).symm)
  exact ⟨inferInstance,IsFractionRing.isFractionRing_of_isLocalization M S L hM,e⟩

variable (k : Type) [Field k] [Algebra R k] [IsFractionRing R k]

lemma coefficients (σ : Type) [Algebra (MvPolynomial σ R) L] [IsFractionRing (MvPolynomial σ R) L] :
    ∃ _ : Algebra (MvPolynomial σ k) L, IsFractionRing (MvPolynomial σ k) L ∧
      ∀ p : MvPolynomial σ R, algebraMap (MvPolynomial σ k) L
        (MvPolynomial.map (algebraMap R k) p) = algebraMap (MvPolynomial σ R) L p := by
  let := MvPolynomial.algebraMvPolynomial (σ:=σ) (R:=R) (S:=k)
  apply localized ((nonZeroDivisors R).map (MvPolynomial.C (σ:=σ)))
  rintro _ ⟨r,hr,rfl⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective σ R)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hr)

lemma coefficients_one [Algebra R[X] L] [IsFractionRing R[X] L] :
    ∃ _ : Algebra k[X] L, IsFractionRing k[X] L ∧
      ∀ p : R[X], algebraMap k[X] L (p.map (algebraMap R k)) = algebraMap R[X] L p := by
  let := Polynomial.algebra (R:=R) (A:=k)
  let := Polynomial.isLocalization (nonZeroDivisors R) k
  apply localized ((nonZeroDivisors R).map C)
  rintro _ ⟨r,hr,rfl⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact (map_ne_zero_iff _ C_injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hr)
lemma split_sum (α β : Type) (F : Type) [Field F] (k : Type) [Field k]
    [Algebra (MvPolynomial β F) k] [IsFractionRing (MvPolynomial β F) k]
    [Algebra (MvPolynomial (α ⊕ β) F) L] [IsFractionRing (MvPolynomial (α ⊕ β) F) L] :
    ∃ _ : Algebra (MvPolynomial α k) L, IsFractionRing (MvPolynomial α k) L ∧
      (∀ i : α, algebraMap (MvPolynomial α k) L (MvPolynomial.X i) =
        algebraMap (MvPolynomial (α ⊕ β) F) L (MvPolynomial.X (.inl i))) ∧
      (∀ j : β, algebraMap (MvPolynomial α k) L
        (MvPolynomial.C (algebraMap (MvPolynomial β F) k (MvPolynomial.X j))) =
        algebraMap (MvPolynomial (α ⊕ β) F) L (MvPolynomial.X (.inr j))) := by
  let e := (MvPolynomial.sumAlgEquiv F α β).symm
  let f := (algebraMap (MvPolynomial (α ⊕ β) F) L).comp e.toRingEquiv.toRingHom
  let := f.toAlgebra
  let : IsFractionRing (MvPolynomial α (MvPolynomial β F)) L :=
    IsFractionRing.of_ringEquiv_left e.toRingEquiv (fun _ => rfl)
  obtain ⟨alg,fr,eq⟩ := coefficients (L:=L) (R:=MvPolynomial β F) k α
  refine ⟨alg,fr,?_,?_⟩
  · intro i
    have z := eq (MvPolynomial.X i)
    change _ = algebraMap (MvPolynomial (α ⊕ β) F) L (e (MvPolynomial.X i)) at z
    simpa [e] using z
  · intro j
    have z := eq (MvPolynomial.C (MvPolynomial.X j))
    change _ = algebraMap (MvPolynomial (α ⊕ β) F) L (e (MvPolynomial.C (MvPolynomial.X j))) at z
    simpa [e] using z

lemma split_one (F : Type) [Field F] (B : Type) [Field B]
    [Algebra (MvPolynomial (Fin 10) F) B] [IsFractionRing (MvPolynomial (Fin 10) F) B]
    [Algebra (MvPolynomial (Fin 11) F) L] [IsFractionRing (MvPolynomial (Fin 11) F) L] :
    ∃ _ : Algebra B[X] L, IsFractionRing B[X] L ∧
      ∀ p : MvPolynomial (Fin 11) F, algebraMap B[X] L
        (((MvPolynomial.finSuccEquiv F 10) p).map (algebraMap (MvPolynomial (Fin 10) F) B)) =
        algebraMap (MvPolynomial (Fin 11) F) L p := by
  let e := (MvPolynomial.finSuccEquiv F 10).symm
  let f := (algebraMap (MvPolynomial (Fin 11) F) L).comp e.toRingEquiv.toRingHom
  let := f.toAlgebra
  let : IsFractionRing (MvPolynomial (Fin 10) F)[X] L :=
    IsFractionRing.of_ringEquiv_left e.toRingEquiv (fun _ => rfl)
  obtain ⟨alg,fr,eq⟩ := coefficients_one (L:=L) (R:=MvPolynomial (Fin 10) F) B
  refine ⟨alg,fr,fun p => ?_⟩
  rw [eq]
  change algebraMap (MvPolynomial (Fin 11) F) L (e (e.symm p)) = _
  rw [AlgEquiv.apply_symm_apply]

#print axioms split_sum
#print axioms split_one
end
end Harborth.BasePaper.Spoke.Cubic
