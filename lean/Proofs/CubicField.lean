import CubicFieldSplit
import CubicScalar
import FamilyWeights
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Coupled Pencil Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {h m n : ℕ}
set_option maxHeartbeats 1600000
open Harborth.Paper1 Harborth.Paper2

abbrev Ground (h : ℕ) := GenField (8+(2*h+1)) (ZMod 2)
abbrev Rest (k : Type) [Field k] := FractionRing (MvPolynomial (Fin 10) k)

def labels (h : ℕ) (i : Fin 8) : Ground h :=
  genNodes (8+(2*h+1)) (ZMod 2) (finSumFinEquiv (.inl i))

theorem labels_independent (h : ℕ) : SixColumn.Independent (labels h) := by
  intro v
  obtain ⟨D,e⟩ := generic_velocity (n:=8+(2*h+1))
    ((Sum.elim v (fun _ => 0)) ∘ finSumFinEquiv.symm)
  refine ⟨D,fun i => ?_⟩
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl] using!
    e (finSumFinEquiv (.inl i))

theorem labels_injective (h : ℕ) : Function.Injective (labels h) :=
  (genNodes_injective _ _).comp (finSumFinEquiv.injective.comp Sum.inl_injective)
theorem grid_fraction (h : ℕ) :
    ∃ _ : Algebra (MvPolynomial (Fin 11) (Ground h)) (Base 5 4 h),
      IsFractionRing (MvPolynomial (Fin 11) (Ground h)) (Base 5 4 h) ∧
      (grid 5 4 h).s = Family.Cubic.nodes (Ground h) (Base 5 4 h) ∧
      (grid 5 4 h).t = fun i => algebraMap (MvPolynomial (Fin 11) (Ground h)) (Base 5 4 h)
        (MvPolynomial.C (labels h i)) := by
  let β := Fin 8 ⊕ Fin (2*h+1)
  let F := ZMod 2
  let e : MvPolynomial β F ≃ₐ[F] MvPolynomial (Fin (8+(2*h+1))) F :=
    MvPolynomial.renameEquiv F finSumFinEquiv
  let f := (algebraMap (MvPolynomial (Fin (8+(2*h+1))) F) (Ground h)).comp e.toRingEquiv.toRingHom
  let := f.toAlgebra
  let : IsFractionRing (MvPolynomial β F) (Ground h) :=
    IsFractionRing.of_ringEquiv_left e.toRingEquiv (fun _ => rfl)
  obtain ⟨alg,fr,p,q⟩ := split_sum (L:=Base 5 4 h) (Fin 11) β F (Ground h)
  refine ⟨alg,fr,funext fun i => (p i).symm,funext fun j => ?_⟩
  have change_label : algebraMap (MvPolynomial β F) (Ground h) (MvPolynomial.X (.inl j)) =
      labels h j := by
    change algebraMap _ _ (e (MvPolynomial.X (.inl j))) = _
    rw [show e (MvPolynomial.X (.inl j)) = MvPolynomial.X (finSumFinEquiv (.inl j)) by simp [e]; rfl]
    rfl
  rw [← change_label,q]
  rfl
#print axioms grid_fraction
theorem grid_tower (k L : Type) [Field k] [Field L]
    [Algebra (MvPolynomial (Fin 11) k) L] [IsFractionRing (MvPolynomial (Fin 11) k) L] :
    ∃ _ : Algebra (Rest k)[X] L, IsFractionRing (Rest k)[X] L ∧
      Family.Cubic.nodes k L 0 = algebraMap (Rest k)[X] L X ∧
      (∀ i : Fin 10, Family.Cubic.nodes k L i.succ = algebraMap (Rest k)[X] L
        (C (Family.Separation.other k (Rest k) i))) ∧
      (∀ v : k, algebraMap (MvPolynomial (Fin 11) k) L (MvPolynomial.C v) =
        algebraMap (Rest k)[X] L (C (algebraMap (MvPolynomial (Fin 10) k) (Rest k) (MvPolynomial.C v)))) := by
  obtain ⟨alg,fr,eq⟩ := split_one (L:=L) k (Rest k)
  refine ⟨alg,fr,?_,?_,?_⟩
  · unfold Family.Cubic.nodes
    rw [← eq,MvPolynomial.finSuccEquiv_X_zero,map_X]
  · intro i
    unfold Family.Cubic.nodes
    rw [← eq,MvPolynomial.finSuccEquiv_X_succ,map_C]
    rfl
  · intro v
    rw [← eq]
    simp [MvPolynomial.finSuccEquiv_apply]

#print axioms grid_tower
end
end Harborth.BasePaper.Spoke.Cubic
