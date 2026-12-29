import ThreeOdd47FirstDefs
import Even47Velocity
import Even47Deriv

/-! R96 (3.1), including the upper endpoint of each odd list. -/
namespace Harborth.ThreeOdd47.Slot.First
open Harborth.Even47 (F weight weight_eq Velocity velocity)
open Harborth.EvenScalar
open Harborth.Paper2 (lagWt_eq_lagrangeWeight)
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {a b e g : ℕ}

structure PairOp (z : O a → k) (e g : ℕ) where
  D : Velocity k
  E : Velocity k
  ev : ∀ p, D (z p) = weight z p * z p ^ (2*e)
  od : ∀ p, E (z p) = weight z p * z p ^ (2*g+1)

namespace PairOp
variable {z : O a → k} (L : PairOp z e g)

def op : k →+ k where
  toFun u := L.E (L.D u) + (if g = a then L.D u else 0)
  map_zero' := by simp
  map_add' := by intros; simp only [map_add]; split <;> abel

theorem constant (u w : k) (hd : L.D w = 0) (he : L.E w = 0) :
    L.op (u*w) = L.op u * w := by
  simp only [op,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Derivation.leibniz,hd,smul_eq_mul,mul_zero,zero_add]
  rw [he,mul_zero,add_zero]
  split <;> ring

theorem pair (hz : Function.Injective z) (he : e ≤ a) (hg : g ≤ a) (p q : O a) :
    L.op (weight z p * weight z q * z p) = (weight z p * weight z q * z p^e * z q^g)^2 := by
  have ev := L.ev
  have od := L.od
  simp_rw [weight_eq,lagWt_eq_lagrangeWeight] at ev od ⊢
  have first := d_even hz (by omega : 2*e ≤ 2*a+1) L.D ev p q 1
  simp only [one_pow,mul_one] at first
  change L.E (L.D _) + (if g = a then L.D _ else 0) = _
  rw [first,L.E.leibniz,d_sq,d_weight hz (by omega : 2*g+1 ≤ 2*a+1) L.E od,
    Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,Nat.cast_one,zero_mul,
    zero_add,Nat.add_sub_cancel,mul_comm 2 g,pow_mul]
  simp only [smul_eq_mul,show (g*2+1=2*a+1) ↔ (g=a) by omega]
  split <;> ring_nf
  simp [show (2:k) = 0 from CharTwo.two_eq_zero]

theorem dual {w : O b → k} (hw : Function.Injective w)
    (hd : ∀ i, L.D (w i) = 0) (he : ∀ i, L.E (w i) = 0)
    (p q : O b) (u v : k) :
    L.op (u * (weight w p * weight w q * w p) * v^2) =
      L.op u * (weight w p * weight w q * w p) * v^2 := by
  rw [L.constant _ _ (d_sq _ _) (d_sq _ _)]
  have h (D : Velocity k) (hD : ∀ i, D (w i) = 0) :
      D (weight w p * weight w q * w p) = 0 := by
    simp only [weight_eq,lagWt_eq_lagrangeWeight,D.leibniz,d_const hw D hD,hD,
      smul_zero,add_zero]
  rw [L.constant _ _ (h _ hd) (h _ he)]
end PairOp

theorem ops (a b e g h i : ℕ) :
    ∃ (L : PairOp (x (a:=a) (h:=b)) e g) (_ : PairOp (y (a:=a) (h:=b)) h i),
      (∀ q, L.D (y q) = 0) ∧ ∀ q, L.E (y q) = 0 := by
  let vx (n : ℕ) : T a b ⊕ T a b → K a b :=
    Sum.elim (Sum.elim (fun p => weight x p * x p ^ n) (fun _ => 0)) (fun _ => 0)
  let vy (n : ℕ) : T a b ⊕ T a b → K a b :=
    Sum.elim (Sum.elim (fun _ => 0) (fun q => weight y q * y q ^ n)) (fun _ => 0)
  obtain ⟨D,d⟩ := velocity (vx (2*e))
  obtain ⟨E,u⟩ := velocity (vx (2*g+1))
  obtain ⟨R,r⟩ := velocity (vy (2*h))
  obtain ⟨S,s⟩ := velocity (vy (2*i+1))
  exact ⟨⟨D,E,fun p => d (.inl (.inl p)),fun p => u (.inl (.inl p))⟩,
    ⟨R,S,fun q => r (.inl (.inr q)),fun q => s (.inl (.inr q))⟩,
    fun q => d (.inl (.inr q)),fun q => u (.inl (.inr q))⟩

#print axioms PairOp.pair
#print axioms ops
end
end Harborth.ThreeOdd47.Slot.First
