import PoleCoefficients
import Mathlib.LinearAlgebra.Lagrange
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {N a d L : ℕ}

theorem interpolate_null {x : Fin N → K} (hx : Function.Injective x)
    {b : ℕ} (hb : b+2 ≤ N) (y : Fin N → K)
    (h : ∀ l ≤ N-b-2, ∑ q, lagrangeWeight x q * x q ^ l * y q = 0) :
    ∃ P : K[X], P.natDegree ≤ b ∧ ∀ q, P.eval (x q) = y q := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show b+1 ≤ (univ : Finset (Fin N)).card by simp; omega)
  let P := Lagrange.interpolate s x y
  have hp : P.natDegree ≤ s.card-1 :=
    natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ hx.injOn)
  rw [hs,Nat.add_sub_cancel] at hp
  let v := fun i => lagrangeWeight x i * (y i - P.eval (x i))
  have hz : ∀ i ∈ s, v i = 0 := by
    intro i hi
    unfold v P; rw [Lagrange.eval_interpolate_at_node _ hx.injOn hi, sub_self,mul_zero]
  have hm : ∀ k ≤ N-1-s.card, ∑ i, v i * x i ^ k = 0 := by
    intro k hk
    rw [hs] at hk
    have hd : (P * X^k).natDegree ≤ N-2 :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    have t := sum_lagrange_eq_zero hx (by omega) hd
    calc
      _ = (∑ i, lagrangeWeight x i * x i ^ k * y i) -
          (∑ i, lagrangeWeight x i * (P * X^k).eval (x i)) := by
        rw [← Finset.sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        simp only [v,eval_mul,eval_pow,eval_X]
        ring
      _ = 0 := by rw [h k (by omega),t,sub_zero]
  exact ⟨P,hp,fun i => Eq.symm (sub_eq_zero.mp ((mul_eq_zero.mp
    (Harborth.Family.Moments.isolate hx v s hz hm i)).resolve_left (lagrangeWeight_ne_zero hx i)))⟩

lemma power_sum {x : Fin N → K} (hx : Function.Injective x)
    (f : ℕ) (h : f < N) :
    ∑ i, lagrangeWeight x i * x i ^ f = if f+1 = N then 1 else 0 := by
  have he := coeff_top_eq_sum_lagrange hx (by omega) (P := X^f)
    (by rw [natDegree_X_pow]; omega)
  simp only [eval_pow,eval_X,coeff_X_pow] at he
  rw [← he]
  split_ifs <;> first | rfl | omega

lemma difference_sum {x : Fin N → K} (hx : Function.Injective x)
    (z : K) (k f : ℕ) (h : k+f+2 ≤ N) :
    ∑ i, lagrangeWeight x i * x i ^ k * (x i-z) * x i ^ f =
      if k+f+2 = N then 1 else 0 := by
  calc
    _ = (∑ i, lagrangeWeight x i * x i ^ (k+f+1)) -
        z * (∑ i, lagrangeWeight x i * x i ^ (k+f)) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [pow_succ,pow_add]; ring
    _ = _ := by
      rw [power_sum hx _ (by omega), power_sum hx _ (by omega),
        if_neg (show k+f+1 ≠ N by omega),mul_zero,sub_zero]
end
end Harborth.PoleCoefficients
