import ThreeOdd47LiftWeight
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

abbrev Vec0 (a b : ℕ) := Box a (b+1) (a+b+1) → K a b

def lead0 (f : Vec0 a b) : Poly a b :=
  ∑ i, if i.2.2.val ≤ b then f i • mono i.1.val i.2.1.val 0 i.2.2.val else 0

def wide0 (f : Vec0 a b) : Poly a b :=
  ∑ i, if b ≤ i.2.2.val then f i • mono i.1.val i.2.1.val (a+b-i.2.2.val) 0 else 0

variable (G : B1 a b 1)

def atB (P : Poly a b) (e g h : ℕ) :=
  ∑ p : O a, ∑ q : O b, ∑ t : O b, weight x p * weight y q * weight y t *
    mask G 0 p q (.inr t) * x p ^ e * y q ^ g * y t ^ h * atPair (p,q) (p,t) P

def atA (P : Poly a b) (e g h : ℕ) :=
  ∑ p : O a, ∑ q : O b, ∑ s : O a, weight x p * weight y q * weight x s *
    mask G 0 p q (.inl s) * x p ^ e * y q ^ g * x s ^ h * atPair (p,q) (s,q) P

structure ZeroTests : Prop where
  diag : ∀ f ∈ limB G 0, ∀ p q, atPair (p,q) (p,q) (lead0 f) = 0
  low : ∀ f ∈ limB G 0, ∀ e g h : ℕ, e ≤ a → g < b → h < b →
    atB G (lead0 f) e g h = 0
  high : ∀ f ∈ limB G 0, ∀ e g h : ℕ, e < a → g < b → h < a →
    (if h+1=a then atB G (lead0 f) e g b else 0) + atA G (xi * wide0 f) e g h = 0

end
end Harborth.ThreeOdd47.Slot.Lim
