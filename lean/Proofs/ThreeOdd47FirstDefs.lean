import ThreeOdd47TransferSpan

/-! R96 §8. Uniform cutoff for the shifts. Both tails stop by a+b+1. -/
namespace Harborth.ThreeOdd47.Slot.First
open Finset
noncomputable section
variable {a b : ℕ}

def shift (T : Tail a b) (j : ℕ) : Poly a b :=
  if j = 0 then T.r 0 else
  ∑ l ∈ Ico j (a+b+1), (l-1).choose (j-1) • (mono (l-j) l 0 0 * T.r l)

def DoneX (G : B1 a b 1) (S : System a b) : Prop :=
  eta ∣ S.J ∧ ∀ j, ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ i ≤ b,
    M G ((mono e i g h + mono g i e h) * (shift S.A j + shift S.B j)) = 0

def Goal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ G : B1 a b 1,
  ∀ S : System a b, Prepared G S → DoneX G S

@[simp] theorem shift_zero (T : Tail a b) : shift T 0 = T.r 0 := by simp [shift]

#print axioms shift_zero
end
end Harborth.ThreeOdd47.Slot.First
