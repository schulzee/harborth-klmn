import FamilySeparation
import TransitiveDetector

namespace Harborth.Family.Separation
open Polynomial Harborth.Paper1

variable {K : Type} [Field K]

/-- Single out the first row node X and keep the other ten nodes aᵢ
    in the coefficient field. Then D is the inverse weight at X, and
    Uᵢ is D times the weight at aᵢ. We use minus signs over all fields. -/
noncomputable def weights (a : Fin 10 → K) (ha : Function.Injective a) : Weights K where
  D := ∏ i, (X-C (a i))
  U := fun i => C (-lagrangeWeight a i) * nodal a i
  degD := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  degU := fun i => by
    rw [natDegree_C_mul (neg_ne_zero.mpr (lagrangeWeight_ne_zero ha i)),nodal_natDegree]

theorem weightNumerator (a : Fin 10 → K) (ha : Function.Injective a) (i : Fin 10) :
    (C (a i) - X) * (weights a ha).U i = C (lagrangeWeight a i) * (weights a ha).D := by
  change (C (a i) - X) * (C (-lagrangeWeight a i) * nodal a i) =
    C (lagrangeWeight a i) * ∏ j, (X - C (a j))
  have eq := Finset.mul_prod_erase Finset.univ (fun j => X-C (a j)) (Finset.mem_univ i)
  rw [← eq, map_neg]
  unfold nodal
  ring

theorem weightLead (a : Fin 10 → K) (ha : Function.Injective a) (i : Fin 10) :
    ((weights a ha).U i).leadingCoeff = -lagrangeWeight a i := by
  change (C (-lagrangeWeight a i) * nodal a i).leadingCoeff = _
  rw [leadingCoeff_mul,leadingCoeff_C,(nodal_monic a i).leadingCoeff,mul_one]

variable {k : Type} [Field k] [CharP k 2]
    [Algebra (MvPolynomial (Fin 10) k) K] [IsFractionRing (MvPolynomial (Fin 10) k) K]

noncomputable def other (k K : Type) [Field k] [Field K]
    [Algebra (MvPolynomial (Fin 10) k) K] (i : Fin 10) :=
  algebraMap (MvPolynomial (Fin 10) k) K (MvPolynomial.X i)

lemma different (k K : Type) [Field k] [Field K]
    [Algebra (MvPolynomial (Fin 10) k) K] [IsFractionRing (MvPolynomial (Fin 10) k) K] :
    Function.Injective (other k K) :=
  (IsFractionRing.injective (MvPolynomial (Fin 10) k) K).comp MvPolynomial.X_injective

noncomputable def onRows (A : Fin 10 → k) (i : Fin 10) : K :=
  other k K i ^ 3 * algebraMap (MvPolynomial (Fin 10) k) K (MvPolynomial.C (A i))

theorem detect (A : Fin 10 → k) (j : Fin 10) (nonzero : A j ≠ 0) :
    ∑ i, ((weights (other k K) (different k K)).U i).leadingCoeff^2 *
      onRows (K:=K) A i ≠ 0 := by
  let w := weights (other k K) (different k K)
  have nz : (w.U j).leadingCoeff ≠ 0 := by
    rw [show w = _ from rfl, weightLead]
    exact neg_ne_zero.mpr (lagrangeWeight_ne_zero (different k K) j)
  simpa only [onRows,other,mul_assoc] using oddMoment A (fun i => (w.U i).leadingCoeff) j nonzero nz

#print axioms detect
#print axioms weightNumerator
end Harborth.Family.Separation
