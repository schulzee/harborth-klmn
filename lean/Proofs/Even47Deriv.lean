import Even47Moment

/-! Lemma 3.4. The action on the selected list suffices. -/
namespace Harborth.Even47
open Harborth.Paper2 Harborth.EvenScalar
variable {k : Type} [Field k] [CharP k 2] {b : ℕ} {x : Fin (2*b) → k}

theorem weight_deriv (hx : Function.Injective x) {h : ℕ} (hh : h ≤ 2*b)
    (D : Derivation ℤ k k) (act : ∀ i, D (x i) = weight x i * x i ^ h) (i : Fin (2*b)) :
    D (weight x i) = (if Odd h then (1:k) else 0) * weight x i ^ 2 * x i ^ (h-1) +
      (if h = 2*b then 1 else 0 : k) * weight x i := by
  have cast : (h:k) = if Odd h then 1 else 0 := by
    split
    · next ho =>
      obtain ⟨t,rfl⟩ := ho
      rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k 2, zero_mul, zero_add, Nat.cast_one]
    · next hn =>
      obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp hn
      rw [ht, Nat.cast_add, CharTwo.add_self_eq_zero]
  simp_rw [weight_eq, lagWt_eq_lagrangeWeight] at act ⊢
  rw [d_weight hx hh D act, cast]

theorem pair_deriv (hx : Function.Injective x) {p q : ℕ} (hp : p ≤ b) (hq : q < b)
    (D E : Derivation ℤ k k)
    (ev : ∀ i, D (x i) = weight x i * x i ^ (2*p))
    (od : ∀ i, E (x i) = weight x i * x i ^ (2*q+1))
    (i j : Fin (2*b)) :
    E (D (weight x i * weight x j * x i)) =
      (weight x i * weight x j * x i ^ p * x j ^ q)^2 := by
  simp_rw [weight_eq, lagWt_eq_lagrangeWeight] at ev od ⊢
  have first := d_even hx (by omega : 2*p ≤ 2*b) D ev i j 1
  simp only [one_pow, mul_one] at first
  rw [first, d_odd hx (by omega : 2*q+1 < 2*b) E od]
  ring

theorem odd_deriv (hx : Function.Injective x) {q : ℕ} (hq : q < b)
    (D : Derivation ℤ k k) (act : ∀ i, D (x i) = weight x i * x i ^ (2*q+1))
    (i : Fin (2*b)) :
    D (weight x i) = (weight x i * x i ^ q)^2 := by
  simp_rw [weight_eq, lagWt_eq_lagrangeWeight] at act ⊢
  simpa only [one_pow, mul_one] using d_odd hx (by omega : 2*q+1 < 2*b) D act i 1

#print axioms weight_deriv
#print axioms pair_deriv
#print axioms odd_deriv
end Harborth.Even47
