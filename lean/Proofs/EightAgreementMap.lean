import EightLocalDefs
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

def A (u : Ix → K) (M : Mask) : (Fin 2 → K) →ₗ[K] (Fin 6 → K) where
  toFun Q t := ∑ j, lagrangeWeight u j * u j ^ t.val * raw u M Q j
  map_add' Q R := by
    funext t
    simp only [raw,Pi.add_apply,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  map_smul' c Q := by
    funext t
    simp only [raw,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma A_apply (u : Ix → K) (M : Mask) (Q : Fin 2 → K) (t : Fin 6) :
    A u M Q t = ∑ j, lagrangeWeight u j * u j ^ t.val * raw u M Q j := rfl
end
end Harborth.EvenStage.Eight
