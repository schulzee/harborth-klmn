import EightAgreementKernel
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {u : Ix → K}
set_option maxHeartbeats 1200000

def entry (u : Ix → K) (Q : Fin 2 → K) (i : Ix) :=
  lagrangeWeight u i * u i^2 * (Q 0 + u i * Q 1)

lemma raw_xor (u : Ix → K) (M N : Mask) (Q : Fin 2 → K) (j : Ix) :
    raw u (fun i k => M i k ^^ N i k) Q j = raw u M Q j + raw u N Q j := by
  unfold raw
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    cases x : M i j <;> cases y : N i j <;> simp [x,y,CharTwo.add_self_eq_zero]

lemma raw_gauge (hu : Function.Injective u) (a b : Ix → Bool) (Q : Fin 2 → K)
    :
    ∃ x y : K, ∀ j, raw u (fun i k => a i ^^ b k) Q j = x + u j * y := by
  obtain ⟨x,y,t⟩ := gauge_kernel hu (M:=fun i k => a i ^^ b k) (O:=∅)
    ⟨a,b,by intros; rfl⟩ Q
  exact ⟨x,y,fun j => t j (notMem_empty _)⟩

def residual (M : Mask) (a b : Ix → Bool) : Mask := fun i j => M i j ^^ (a i ^^ b j)

lemma raw_residual (hu : Function.Injective u) (M : Mask) (a b : Ix → Bool) (Q : Fin 2 → K) :
    ∃ x y : K, ∀ j, raw u (residual M a b) Q j = raw u M Q j + (x + u j * y) := by
  obtain ⟨x,y,e⟩ := raw_gauge hu a b Q
  exact ⟨x,y,fun j => by unfold residual; rw [raw_xor,e]⟩

lemma raw_one (u : Ix → K) (M : Mask) (Q : Fin 2 → K) (i j : Ix)
    (off : ∀ k, k ≠ j → k ≠ i → M k j = false) :
    raw u M Q j = entry u Q i * (u i + u j) * (M i j).toNat := by
  unfold raw
  rw [sum_eq_single i]
  · unfold entry; ring
  · intro k _ ne
    by_cases e : k = j
    · subst k; simp [CharTwo.add_self_eq_zero]
    simp [off k e ne]
  · simp

end
end Harborth.EvenStage.Eight
