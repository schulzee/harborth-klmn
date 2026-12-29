import SpokeStrict
import SpokeCoupledDefs
/-! §5. Before taking coefficients, multiply the mixed equations by the
moving terminal weight. Scaling the variable accounts for every power of z. -/
namespace Harborth.BasePaper.Spoke
open Polynomial Finset Harborth.ParallelSmallOdd Coupled
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

theorem scale_coeff (P : K[X]) (z : K) (n : ℕ) :
    (P.comp (X*C z)).coeff n = P.coeff n * z^n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp,coeff_add,hp,hq,add_mul]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← mul_assoc,← map_pow,coeff_mul_C,coeff_C_mul_X_pow]
    by_cases hi : i = n
    · subst i; simp
    simp [Ne.symm hi]

theorem mixed_coeff (G : Grid K (2*a+1) (2*d)) (p q : Index a d h) (f : K[X])
    (u : Term a d) (v : Cell a d) (z : K) (N ax ay : ℕ) :
    (f * sp p G u z * gp q (G.t v.2) (G.s v.1) * (weight G N ax ay u).comp (X * C z)).coeff N =
    ∑ t ∈ range (N+1), if t + (p.k-h) + (h-q.k) ≤ N then
      f.coeff t * z ^ (p.k + (N-(t+(p.k-h)+(h-q.k)))) *
        moving G N ax ay p.j (N-(t+(p.k-h)+(h-q.k))) u * gg q (G.t v.2) (G.s v.1) else 0 := by
  let P := weight G N ax ay u * face G p.j u
  have eq : f * sp p G u z * gp q (G.t v.2) (G.s v.1) * (weight G N ax ay u).comp (X*C z) =
      f * (X^((p.k-h)+(h-q.k)) * P.comp (X*C z) * C (z^p.k * gg q (G.t v.2) (G.s v.1))) := by
    simp only [sp,gp,P,face,add_comp,mul_comp,pow_comp,X_comp,one_comp,C_comp,pow_add,map_mul]
    ring
  rw [eq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.mp ht
  simp only [coeff_mul_C,coeff_X_pow_mul',scale_coeff]
  split_ifs with lt lt'
  · rw [show N-t-((p.k-h)+(h-q.k)) = N-(t+(p.k-h)+(h-q.k)) by omega,pow_add]
    unfold moving P
    ring
  · omega
  · omega
  simp
#print axioms mixed_coeff
end
end Harborth.BasePaper.Spoke
