import TwoEven47GridScaled
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {f : Vec a d j} {v : Small a d j} {n h : ℕ}
def atA (D : B1 a d) (P : Slot a d) (e g h : ℕ) :=
  ∑ p : A a, ∑ q : A d, ∑ r : A a,
    base D (.inl r) p q e g * (weight s r * s r ^ h * P q p q r)
def atB (D : B1 a d) (P : Slot a d) (e g h : ℕ) :=
  ∑ p : A a, ∑ q : A d, ∑ t : A d,
    base D (.inr t) p q e g * (weight u t * u t ^ h * P q p t p)

theorem raw_red (D : B1 a d) (k : Normal f v) (lo : a ≤ n)
    (hi : 2*a-1 ≤ n+h) (hh : h ≤ a+d-1) (e g : ℕ) :
    Red (eps (K a d)^n * raw D f e g h)
      (uProd a d * 0^(n+h-(2*a-1)) * atA D (lead v) e g h +
       uProd a d * 0^(n-a) * atB D (wide v) e g (a+d-1-h)) := by
  simp only [raw,atA,atB,mul_sum,Fintype.sum_sum_type,mul_add,sum_add_distrib]
  apply Red.add
  · apply Red.sum; intro p _
    apply Red.sum; intro q _
    apply Red.sum; intro r _
    have z := (Red.const (base D (.inl r) p q e g)).mul (scale_a k hi p r q)
    convert z using 1
    · rw [mul_left_comm]
    ring
  apply Red.sum; intro p _
  apply Red.sum; intro q _
  apply Red.sum; intro t _
  have z := (Red.const (base D (.inr t) p q e g)).mul (scale_b k lo hh p q t)
  convert z using 1
  · rw [mul_left_comm]
  ring

#print axioms raw_red
end
end Harborth.TwoEven47.Special
