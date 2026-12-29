import EvenScalarVanishing
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d p q : ℕ}
variable {G : Grid K (2*a) (2*d)} (B : Axis G.u G.s p q)

def κ (G : Grid K (2*a) (2*d)) (v : K) := G.μ (2*d+1) + v * G.τ + v^2

omit [CharP K 2] in
theorem d_tau : B.D G.τ = G.μ (2*p) := by
  simp only [τ,μ,map_sum,B.even,lagWt_eq_lagrangeWeight]

omit [CharP K 2] in
theorem e_tau : B.E G.τ = G.μ (2*q+1) := by
  simp only [τ,μ,map_sum,B.odd,lagWt_eq_lagrangeWeight]

theorem d_wt (hp : p ≤ d) (j : Fin (2*d)) :
    B.D (lagWt G.u j) = (if p=d then 1 else 0 : K) * lagWt G.u j := by
  rw [weight_derivative G.hu (by omega) B.D B.even,Nat.cast_mul,CharP.cast_eq_zero K 2,
    zero_mul,zero_mul,zero_mul,zero_add]
  simp

theorem e_wt (hq : q < d) (j : Fin (2*d)) :
    B.E (lagWt G.u j) = (lagWt G.u j * G.u j^q)^2 := by
  have e := d_odd G.hu (by omega : 2*q+1 < 2*d) B.E (by
    intro i; rw [B.odd,lagWt_eq_lagrangeWeight]) j 1
  simpa [lagWt_eq_lagrangeWeight] using e

theorem d_mu (hp : p ≤ d) :
    B.D (G.μ (2*d+1)) = (if p=d then 1 else 0 : K) * G.μ (2*d+1) + G.μ (d+p)^2 := by
  simp only [μ,← lagWt_eq_lagrangeWeight,map_sum,Finset.mul_sum,CharTwo.sum_sq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ,B.D.leibniz,d_wt B hp,B.D.leibniz,B.even,
    show G.u j^(2*d) = (G.u j^d)^2 by ring,deriv_square,smul_zero,add_zero]
  simp only [smul_eq_mul]
  ring

theorem d_kappa (hp : p ≤ d) (j : Fin (2*d)) :
    B.D (lagWt G.u j * G.κ (G.u j)) =
    lagWt G.u j * ((if p=d then 1 else 0 : K) * (G.u j*G.τ + G.u j^2) +
      G.μ (d+p)^2 + G.u j * G.μ (2*p) + G.τ * (lagWt G.u j * G.u j^(2*p))) := by
  rw [κ,B.D.leibniz,d_wt B hp,map_add,deriv_square,add_zero,map_add,
    d_mu B hp,B.D.leibniz,d_tau B,B.even]
  simp only [smul_eq_mul]
  have z := CharTwo.add_self_eq_zero
    (lagWt G.u j * ((if p=d then 1 else 0 : K) * G.μ (2*d+1)))
  linear_combination z


def α (G : Grid K (2*a) (2*d)) (p : ℕ) (v : K) :=
  G.μ (d+p) + if p = d then v else 0

theorem d_kappa_sq (hp : p ≤ d) (j : Fin (2*d)) :
    B.D (lagWt G.u j * G.κ (G.u j)) =
      lagWt G.u j * G.α p (G.u j)^2 + G.τ * (lagWt G.u j * G.u j^p)^2 := by
  rw [d_kappa B hp,α,CharTwo.add_sq]
  by_cases eq : p = d
  · subst p
    rw [if_pos rfl,if_pos rfl,G.mu_next]
    linear_combination CharTwo.add_self_eq_zero (lagWt G.u j * (G.u j * G.τ))
  rw [if_neg eq,if_neg eq,G.mu_zero (show 2*p+2 ≤ 2*d by omega)]
  ring

omit [CharP K 2] in
theorem alpha_eq (G : Grid K (2*a) (2*d)) (hq : q < d) (v : K) :
    G.α q v = G.μ (2*q+1) := by
  rw [α,if_neg hq.ne,add_zero]
  by_cases top : q+1 = d
  · rw [G.mu_top (show d+q+1 = 2*d by omega),G.mu_top (by omega)]
  rw [G.mu_zero (show d+q+2 ≤ 2*d by omega),G.mu_zero (by omega)]

theorem de_kappa (hp : p ≤ d) (hq : q < d) (j : Fin (2*d)) :
    B.E (B.D (lagWt G.u j * G.κ (G.u j))) =
      (lagWt G.u j * (G.α p (G.u j) * G.u j^q + G.α q (G.u j) * G.u j^p))^2 := by
  rw [d_kappa_sq B hp,map_add,B.E.leibniz,deriv_square,e_wt B hq,B.E.leibniz,
    deriv_square,e_tau B,G.alpha_eq hq]
  simp only [smul_eq_mul]
  have h : G.μ (2*q+1) ^ 2 = G.μ (2*q+1) := by
    by_cases top : q+1 = d
    · rw [G.mu_top (by omega),one_pow]
    rw [G.mu_zero (by omega),zero_pow (by decide : 2 ≠ 0)]
  rw [mul_pow (lagWt G.u j) (_ + _),CharTwo.add_sq,mul_pow (G.μ (2*q+1)),h]
  ring

#print axioms de_kappa
end
end Harborth.EvenScalar.Grid
