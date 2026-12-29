import TransitiveDetector
import BaseRank

namespace Harborth.BasePaper
open Polynomial Harborth.Paper1

variable {K : Type} [Field K]

/-- Complementary local degree caps turn a normalized product into a
cycle whenever the global weights restrict to the local Lagrange weights. -/
theorem starCycle {N p q : ℕ} (node μ ρ σ : Fin N → K) (κ : K)
    (distinct : Function.Injective node) (caps : p + q = N)
    (normalize : ∀ i, μ i * ρ i * σ i = κ * lagrangeWeight node i)
    (f g : K[X]) (hf : f.natDegree < p) (hg : g.natDegree < q) :
    ∑ i, μ i * (ρ i * f.eval (node i)) * (σ i * g.eval (node i)) = 0 := by
  have degree : (f*g).natDegree ≤ N-2 := le_trans (natDegree_mul_le) (by omega)
  have vanish := sum_lagrange_eq_zero distinct (by omega) degree
  rw [← mul_zero κ, ← vanish, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul, ← mul_assoc κ, ← normalize]
  ring

/-- Tensor evaluation on a pair of edges. -/
noncomputable def tensorEval {E I : Type} [Fintype I] (x : I → E → K) (F : I × I → K)
    (e f : E) := ∑ i, F i * (x i.1 e * x i.2 f)

/-- The first step of Lemma 3.2(a): a tensor weighted in opposite orders
pairs to zero against the ribbon matrix. The input is only the cycle
identity on products of single basis vectors. -/
theorem ribbonTensor {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
    (x : I → E → K) (y : J → E → K) (μ : E → K) (R : E × E → K)
    (cycles : ∀ i j k l, ∑ p : E × E,
      (μ p.1 * x i p.1 * y j p.1) * (μ p.2 * x k p.2 * y l p.2) * R p = 0)
    (F : I × I → K) (Z : J × J → K) :
    ∑ p : E × E, μ p.1 * μ p.2 * tensorEval x F p.1 p.2 *
      tensorEval y Z p.2 p.1 * R p = 0 := by
  calc
    _ = ∑ p : E × E, ∑ i : I × I, ∑ j : J × J, (F i * Z j) *
        ((μ p.1 * x i.1 p.1 * y j.2 p.1) *
        (μ p.2 * x i.2 p.2 * y j.1 p.2) * R p) := by
      apply Finset.sum_congr rfl
      intro p _
      unfold tensorEval
      rw [Finset.mul_sum _ _ (μ p.1 * μ p.2), Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intros; ring
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.mul_sum,cycles,mul_zero]

#print axioms starCycle
#print axioms ribbonTensor
end Harborth.BasePaper
