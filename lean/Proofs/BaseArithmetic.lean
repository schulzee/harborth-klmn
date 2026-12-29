import BaseRank

namespace Harborth.BasePaper
open Harborth.MainConjecture

/-- The dimension of the three-pencil polynomial box, with D = a+b+c. -/
def h (a b c : ℕ) := a*b + a*c + b*c + a + b + c + 1
def T (a b c : ℕ) := (h a b c).choose 2
def U (a b c l m n : ℕ) := l * (b+c+1).choose 2 +
  m * (a+c+1).choose 2 + n * (a+b+1).choose 2

theorem doubleChoose (x : ℕ) : 2 * (x+1).choose 2 = x*(x+1) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose (x+1) 2
  simpa [Nat.descFactorial_succ, Nat.factorial] using eq.symm

theorem corners (a b c : ℕ) :
    h a b c + (a+1).choose 2 + (b+1).choose 2 + (c+1).choose 2 =
    (a+b+c+2).choose 2 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  change _ = 2 * (a+b+c+1+1).choose 2
  rw [mul_add, mul_add, mul_add, doubleChoose, doubleChoose, doubleChoose, doubleChoose]
  unfold h
  ring

theorem twiceU (a b c l m n : ℕ) : 2 * U a b c l m n =
    l * ((b+c)*(b+c+1)) + m * ((a+c)*(a+c+1)) + n * ((a+b)*(a+b+1)) := by
  unfold U
  rw [mul_add, mul_add, mul_left_comm 2 l, mul_left_comm 2 m, mul_left_comm 2 n,
    doubleChoose, doubleChoose, doubleChoose]

lemma oddProduct (a b : ℕ) : (2*a+1)*(2*b+1)/2 = 2*a*b+a+b := by
  rw [show (2*a+1)*(2*b+1) = 2*(2*a*b+a+b)+1 by ring]
  omega

lemma evenProduct (a b : ℕ) : a*(2*b)/2 = a*b := by
  rw [mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]

theorem twoOdd (a b c : ℕ) :
    H (2*a+1) (2*b+1) (2*(c+1)) + U a b (c+1) (2*a+1) (2*b+1) (2*(c+1)) =
    T a b (c+1) + T a b c + h a b c := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  unfold H
  simp only [z_even, z_odd, Nat.add_sub_cancel, oddProduct, evenProduct]
  rw [mul_add, twiceU, mul_add 2 (T _ _ _ + T _ _ _), mul_add 2 (T _ _ _)]
  unfold T h
  rw [doubleChoose, doubleChoose]
  ring

theorem oneOdd (a b c : ℕ) :
    H (2*a+1) (2*(b+1)) (2*(c+1)) + U a b (c+1) (2*a+1) (2*(b+1)) (2*(c+1)) +
      (2*a+1)*(c+1) = T a b (c+1) + T a (b+1) c + h a (b+1) c := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  unfold H
  simp only [z_even, z_odd, Nat.add_sub_cancel, evenProduct]
  rw [mul_add, mul_add, twiceU, mul_add 2 (T _ _ _ + T _ _ _), mul_add 2 (T _ _ _)]
  unfold T h
  rw [doubleChoose, doubleChoose]
  ring

theorem allOdd (a b c : ℕ) :
    H (2*a+1) (2*b+1) (2*c+1) + U a b c (2*a+1) (2*b+1) (2*c+1) = 2 * T a b c := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  unfold H
  simp only [z_odd, oddProduct]
  rw [mul_add, twiceU]
  unfold T h
  rw [doubleChoose]
  ring

#print axioms corners
#print axioms twoOdd
#print axioms oneOdd
#print axioms allOdd
end Harborth.BasePaper
