import SevenTraceDefs
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {d i : ℕ}
set_option maxHeartbeats 2200000

abbrev Raw (K : Type) (d : ℕ) := Slot 3 d 2 → Slot 3 d 2 → K

def rawEval (A : Raw K d) (u s v y : K) :=
  ∑ p, ∑ q, A p q * term p u s * term q v y

def capSlot (i : ℕ) (p q : Slot 3 d 2) : Prop :=
  p.1.val < d ∧ q.1.val < d ∧ p.2.val + q.2.val + i ≤ 4 ∧
  p.1.val + q.2.val + i ≤ d ∧ q.1.val + p.2.val + i ≤ d ∧
  p.2.val ≤ p.1.val + 2 ∧ q.2.val ≤ q.1.val + 2

def CapsAt (i : ℕ) (J : Coeff K 3 d 2) :=
  ∀ z, J z ≠ 0 → capSlot i z.val.1 z.val.2

def CapsAtRaw (i : ℕ) (A : Raw K d) :=
  ∀ p q, A p q ≠ 0 → capSlot i p q

def E (D : Data K 7 (2*d)) (W : Func K) (p q k l : ℕ) :=
  D.quad D.lift (fun u s v y => (u+v) * W u s v y * u^p * v^q * s^k * y^l)

def Small (D : Data K 7 (2*d)) (W : Func K) :=
  ∀ p q k l : ℕ, p+2 ≤ d → q+2 ≤ d → k ≤ 3 → l ≤ 3 → E D W p q k l = 0
end
end Harborth.BasePaper.Spoke.Seven
