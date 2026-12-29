import EvenScalarCommon
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Polynomial
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (G : Grid K (2*a) (2*d))

def μ (k : ℕ) := ∑ i, lagrangeWeight G.u i * G.u i^k

theorem mu_zero {k} (hk : k+2 ≤ 2*d) : G.μ k = 0 := by
  exact (Deg.power k).mono (by omega : k ≤ 2*d-2) |>.sum G.hu G.col

theorem mu_top {k} (hk : k+1 = 2*d) : G.μ k = 1 := by
  have eq := coeff_top_eq_sum_lagrange G.hu (by omega) (P := Polynomial.X^ k)
    (by rw [natDegree_X_pow]; omega)
  simpa [μ,coeff_X_pow,show 2*d-1 = k by omega] using eq.symm

theorem mu_next : G.μ (2*d) = G.τ := by
  have hd := G.col
  let P : K[X] := ∏ i, (Polynomial.X - C (G.u i))
  have hP : P.IsMonicOfDegree (2*d) :=
    ⟨by simp [P],monic_prod_X_sub_C G.u Finset.univ⟩
  have hX : (Polynomial.X^(2*d) : K[X]).IsMonicOfDegree (2*d) := ⟨by simp,monic_X_pow _⟩
  have ht := IsMonicOfDegree.natDegree_sub_lt (by omega) hX hP
  have eq := coeff_top_eq_sum_lagrange G.hu (by omega) (P := Polynomial.X^(2*d)-P) (by omega)
  have ev (i) : P.eval (G.u i) = 0 := by
    simp only [P,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have nc : P.nextCoeff = -G.τ := by
    unfold P τ
    rw [Monic.nextCoeff_prod _ _ (fun i _ => monic_X_sub_C _)]
    simp
  rw [nextCoeff_of_natDegree_pos (by rw [hP.natDegree_eq]; omega),hP.natDegree_eq] at nc
  simpa [coeff_sub,coeff_X_pow, show 2*d-1 ≠ 2*d by omega, show 2*d ≠ 2*d-1 by omega,
    ev,nc,μ] using eq.symm

def P₀ (J : Coeff K) (p : ℕ) : Tri K := fun x v y =>
  ∑ f : Fin (d+2), G.μ (f.val+p) * part a d J f x v y

theorem P₀_below (J : Coeff K) (p : ℕ) (lo : p < d-2) : G.P₀ J p = 0 := by
  funext x v y
  apply Finset.sum_eq_zero
  intro f _
  rw [G.mu_zero (by omega),zero_mul]

theorem P₀_low (hd : 3 ≤ d) (J : Coeff K) : G.P₀ J (d-2) = part a d J (d+1) := by
  funext x v y
  unfold P₀
  rw [Finset.sum_eq_single_of_mem (⟨d+1,by omega⟩ : Fin (d+2)) (Finset.mem_univ _)]
  · rw [G.mu_top (by simp; omega),one_mul]
  intro f _ nf
  simp only [Ne,Fin.ext_iff] at nf
  rw [G.mu_zero (by omega),zero_mul]

theorem P₀_high (hd : 3 ≤ d) (J : Coeff K) : G.P₀ J (d-1) =
    fun x v y => part a d J d x v y + G.τ * part a d J (d+1) x v y := by
  funext x v y
  let t : Fin (d+2) := ⟨d,by omega⟩
  let u : Fin (d+2) := ⟨d+1,by omega⟩
  have ne : t ≠ u := by simp [t,u]
  unfold P₀
  rw [← Finset.sum_subset (Finset.subset_univ ({t,u} : Finset (Fin (d+2))))]
  · rw [Finset.sum_pair ne]
    simp only [t,u,G.mu_top (show d+(d-1)+1 = 2*d by omega),one_mul,
      show d+1+(d-1) = 2*d by omega,G.mu_next]
  intro f _ nf
  simp only [Finset.mem_insert,Finset.mem_singleton,t,u,Fin.ext_iff] at nf
  rw [G.mu_zero (by omega),zero_mul]

#print axioms P₀_high
end
end Harborth.EvenScalar.Grid
