import TwoEven47Paths
import AllEvenThreeAxisReduction

namespace Harborth.TwoEven47
open Finset Even47 Harborth.MainConjecture
variable {a d n : ℕ} {G : B1 a d} {m : ℕ → ℤ} {b : ℕ → ℕ → ℤ}

/-- Cost bound for the complementary cut. The odd extra move costs half σ(0). -/
theorem complementary (h : Moves G n m b) {cut : ℤ}
    (start : 2*cut ≤ 2*b 0 (n/2) + Parity.eps n * sigma G 0) :
    8*cut ≤ 4*twiceSigma G + BipTable.eightVariance n m := by
  have s : (twiceSigma G:ℤ) = sigma G 0 + 2*tail G := by
    simp [twiceSigma,tail]
  rw [← cost_sum,s]
  rcases (show Parity.eps n = 0 ∨ Parity.eps n = 1 by unfold Parity.eps; omega) with e|e
  · rw [e] at start ⊢
    linarith only [start,diag_first h,eval_first h]
  · rw [e] at start ⊢
    linarith only [start,diag_first h]

def tau (a d n : ℕ) : ℤ := (a:ℤ)*d*n*(a+d-2)

theorem two_z (a : ℕ) : (z (2*a):ℤ) = (a:ℤ)*(a-1) := by
  have h := Parity.z_fourfold (2*a)
  rw [Parity.eps_two] at h
  push_cast at h
  linarith

theorem split_H (a d n : ℕ) :
    (H (2*a) (2*d) n:ℤ) =
      (a:ℤ)*(a-1)*d*(d-1) + z (2*(a+d))*(z n:ℤ) + tau a d n := by
  have half (u : ℕ) : 2*u*n/2 = u*n := by rw [mul_assoc]; omega
  rw [H,half,half,Nat.mul_add 2 a d,z_add]
  push_cast
  rw [two_z,two_z]
  unfold tau
  ring

/-- The exact two-even transfer, before the theorem on ordered zeros.
The mixed count, the two moves and the list bound are explicit inputs. -/
theorem transfer (h : Moves G n m b) {cut mix tc : ℤ}
    (start : 2*cut ≤ 2*b 0 (n/2) + Parity.eps n * sigma G 0)
    (mixed : tau a d n ≤ mix + cut) :
    4*(2*excess G - twiceSigma G) +
        (8*(tc - z (2*(a+d))*(z n:ℤ)) - BipTable.eightVariance n m) ≤
      8*((gridCount G:ℤ)+tc+mix - H (2*a) (2*d) n) := by
  rw [split_H]
  unfold excess
  linarith only [mixed,complementary h start]

/-- Source r93 (1) and (29), in doubled integral units. -/
def ExactGrid : Prop :=
  ∀ {a d : ℕ}, 2 ≤ a → 2 ≤ d → ∀ G : B1 a d,
    (twiceSigma G:ℤ) ≤ 2*excess G

theorem exact_of_ordered (G : B1 a d) {loss slack ker : ℤ}
    (identity : (twiceSigma G:ℤ) = 2*(excess G + ker - loss - slack))
    (injective : ker = 0) (h₁ : 0 ≤ loss) (h₂ : 0 ≤ slack) :
    2*(loss+slack) = 2*excess G - twiceSigma G ∧ (twiceSigma G:ℤ) ≤ 2*excess G := by
  constructor <;> linarith

#print axioms complementary
#print axioms split_H
#print axioms transfer
#print axioms exact_of_ordered
end Harborth.TwoEven47
