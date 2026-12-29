import EvenStageDelete
import EvenScalarDegrees

namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Harborth.EvenScalar Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 1000000
variable (D : Data K (2*m+1) 8)

def pathSum (M : Fin 8 → Fin 8 → Fin (2*m+1) → K) (F : K → K → K → K) :=
  ∑ i, ∑ j, ∑ a, lagrangeWeight D.u i * lagrangeWeight D.u j * lagrangeWeight D.x a *
    M i j a * F (D.u i) (D.u j) (D.x a)

def VV (r : Fin (2*m+1)) : (K → K → K → K) →ₗ[K] K where
  toFun := pathSum D (fun i j a => D.matrix r i a j)
  map_add' f g := by simp [pathSum,mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [pathSum,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma VV_apply (r : Fin (2*m+1)) (F : K → K → K → K) :
    VV D r F = ∑ i, ∑ j, ∑ a, lagrangeWeight D.u i * lagrangeWeight D.u j *
      lagrangeWeight D.x a * D.matrix r i a j * F (D.u i) (D.u j) (D.x a) := rfl

