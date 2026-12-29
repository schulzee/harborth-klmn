import EvenScalarColumn
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d p q k l : ℕ}
variable {G : Grid K (2*a) (2*d)} (B : Axis G.u G.s p q)

def top (G : Grid K (2*a) (2*d)) (p : ℕ) (v D U : K) :=
  (if p=d then D else 0) + G.α p v * U

theorem de_pair (hp : p ≤ d) (hq : q < d) (j : Fin (2*d)) (D U : K) :
    B.E (B.D (lagWt G.u j * (D^2 + G.κ (G.u j) * U^2))) =
      (lagWt G.u j * (G.top p (G.u j) D U * G.u j^q + G.top q (G.u j) D U * G.u j^p))^2 := by
  rw [mul_add,← mul_assoc (lagWt G.u j) (G.κ (G.u j)),map_add,
    B.D.leibniz,deriv_square,smul_zero,zero_add,smul_eq_mul,
    B.D.leibniz,deriv_square,smul_zero,zero_add,smul_eq_mul,map_add,
    B.E.leibniz,deriv_square,smul_zero,add_zero,smul_eq_mul,
    B.E.leibniz,deriv_square,smul_zero,add_zero,smul_eq_mul,de_kappa B hp hq,d_wt B hp,
    top,top,if_neg hq.ne]
  by_cases eq : p = d
  · rw [if_pos eq,if_pos eq,one_mul,e_wt B hq,← mul_pow,← mul_pow,← CharTwo.add_sq]
    congr 1; ring
  rw [if_neg eq,if_neg eq,zero_mul,map_zero,mul_zero,zero_add]
  ring

theorem de_outer (r t : Fin (2*a)) (c z : K) (bin : c^2 = c) :
    B.E (B.D (factor G.s t r * c * z)) = factor G.s t r * c * B.E (B.D z) := by
  have dz (L : Velocity K) (h : ∀ i, L (G.s i) = 0) : L (factor G.s t r * c) = 0 := by
    rw [L.leibniz,← bin,deriv_square,factor_constant L h,smul_zero,smul_zero,zero_add]
  rw [B.D.leibniz,dz B.D B.offD,smul_zero,add_zero,smul_eq_mul,B.E.leibniz,
    dz B.E B.offE,smul_zero,add_zero,smul_eq_mul]

theorem mixed (A : Axis G.s G.u l k) (hp : p ≤ d) (hq : q < d)
    (hk : k < a) (hl : l ≤ a) (r t : Fin (2*a)) (j : Fin (2*d))
    (c D U : K) (bin : c^2 = c) :
    A.E (A.D (B.E (B.D (G.wt r t j * c * (G.s t * (D^2 + G.κ (G.u j) * U^2)))))) =
      (G.wt r t j * c * (G.top p (G.u j) D U * G.u j^q + G.top q (G.u j) D U * G.u j^p)
        * (G.s r^k * G.s t^l))^2 := by
  have eq (x : K) : G.wt r t j * c * (G.s t * x) =
      factor G.s t r * c * (lagWt G.u j * x) := by
    simp only [wt,factor,lagWt_eq_lagrangeWeight]
    ring
  rw [eq,de_outer B r t c _ bin,de_pair B hp hq]
  have out (x : K) :
      A.E (A.D (factor G.s t r * c * x^2)) = (powerWeight G.s t r l k * c * x)^2 := by
    rw [mul_assoc,← bin,← mul_pow,A.D.leibniz,deriv_square,smul_zero,zero_add,
      smul_eq_mul,A.E.leibniz,deriv_square,smul_zero,add_zero,smul_eq_mul,
      A.eval G.hs (by omega) (by omega),bin]
    ring
  rw [out]
  simp only [powerWeight,wt,lagWt_eq_lagrangeWeight]
  ring

#print axioms mixed
end
end Harborth.EvenScalar.Grid
