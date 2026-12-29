import Even47Double
import Even47Parity

namespace Harborth.Even47.BipTable
open Finset Module Harborth.EvenStage.Positive.Filtration Harborth.MainConjecture
noncomputable section

def eightVariance (n : ℕ) (m : ℕ → ℤ) : ℤ :=
  ∑ e ∈ range (n+1), (((2:ℤ)*e-n)^2 - Parity.eps n) * m e

theorem nonnegative (n : ℕ) (m : ℕ → ℤ) (hm : ∀ e, 0 ≤ m e) :
    0 ≤ eightVariance n m := by
  refine sum_nonneg fun e _ => mul_nonneg ?_ (hm e)
  unfold Parity.eps
  by_cases h : (2:ℤ)*e-n = 0
  · rw [h]; simp; omega
  have u : (2:ℤ)*e-n ≤ -1 ∨ 1 ≤ (2:ℤ)*e-n := by omega
  have l : ((2:ℤ)*e-n)^2 ≥ 1 := by rcases u with u|u <;> nlinarith
  omega

theorem variance_bound {n : ℕ} {r c : ℤ} {m : ℕ → ℤ}
    (mass : ∑ e ∈ range (n+1), m e = 2*r)
    (bound : (n:ℤ)*(n-1)*r ≤ 2*c + ∑ e ∈ range (n+1), (e:ℤ)*(n-e)*m e) :
    eightVariance n m ≤ 8*(c-r*z n) := by
  have eq : eightVariance n m =
      ((n:ℤ)^2 - Parity.eps n)*(2*r) - 4*∑ e ∈ range (n+1), (e:ℤ)*(n-e)*m e := by
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    ring
  rw [eq]
  linear_combination 4*bound + 2*r*Parity.z_fourfold n

variable {C K : Type} [Fintype C] [DecidableEq C] {a : ℕ}
variable [Field K] [CharP K 2] [Algebra F K] [Infinite K]
variable (B : BipTable a C) (x : A a → K) (y : C → K)

theorem estimate (ha : 2 ≤ a) (hx : AlgebraicIndependent F x) (hy : Function.Injective y)
    (b : C) :
    let v := eightVariance (Fintype.card C) (w (D y (B.cells.U x b)))
    0 ≤ v ∧ v ≤ 8*(B.count - (z (2*a) : ℤ)*z (Fintype.card C)) := by
  have r : Fintype.card (BoxIndex a) = z (2*a) := by
    simp only [BoxIndex,Fintype.card_prod,Fintype.card_fin,z]
    congr 1 <;> omega
  have top := gain_top y (B.cells.U x b)
  rw [Fintype.card_sum,r,Nat.cast_add,← two_mul] at top
  refine ⟨nonnegative _ _ (weight_nonneg y _),variance_bound ((sum_w _ _).trans top) ?_⟩
  have h := B.total x ha hx b
  rw [r] at h
  exact h.trans (by gcongr; exact intersection y _ hy (B.cells.V x b) (B.cells.disjoint x ha hx b))

#print axioms estimate
end
end Harborth.Even47.BipTable
