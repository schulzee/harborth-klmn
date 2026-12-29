import FourColumnBoundaryScale
import FourColumnDescentStar

namespace Harborth.BasePaper.Spoke.Four
open Harborth.BasePaper.Spoke.NoPole Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.FourColumn Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}
variable {h : ℕ} {U : I a h → I a h → K} {s : Fin (2*a+1) → K} {T u : Fin 4 → K}
  {φ : K →+* Fr K} {c : Fr K} {P : Coefs K a} {J : NoPole.Tensor K a 2}
  (A : Reduced U s T u φ c P J)

lemma contract_one (hu : Function.Injective u) (low : Low J) (r j t) :
    contracted s u J 1 r j t = topH s J r t := by
  have v := extract (d:=2) hu J (u j) (r:=1) (by decide)
  rw [if_pos (by decide)] at v
  simpa [contracted,atGrid,top,topH,Fin.sum_univ_succ,low 2 1 (by decide),
    low 2 2 (by decide)] using congrArg (ev _ (s r) (s t)) v

lemma coeff3 (u : Fin 4 → K) (hu : Function.Injective u) (v : Fin 4 → K) :
    v 3 = ∑ i, lagrangeWeight u i * ∑ p : Fin 4, u i ^ p.val * v p := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  have e (p : Fin 4) : (∑ i, lagrangeWeight u i * u i ^ p.val * v p) =
      if p = 3 then v p else 0 := by
    rw [← sum_mul]
    have t := NoPole.weight hu 0 p.val (by omega)
    simp only [wt,pow_zero,mul_one,zero_add] at t
    rw [t]
    fin_cases p <;> simp
  simp_rw [e]; simp

include A in
lemma initial_top (hu : Function.Injective u) (low : Low J) (r j t) :
    (P 3 r j t).eval 0 = topH s J r t := by
  rw [coeff3 u hu (fun p => (P p r j t).eval 0)]
  simp_rw [A.initial]
  rw [← contract_one (s:=s) hu low r j t]
  have z := mean_zero s hu J r t j
  rw [← add_zero (contracted _ _ _ _ _ _ _),← mul_zero (u j),← z]
  simp only [contracted,wt,atGrid,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

def Z (x y : K) : Fr K := 1 + δ K * cst K x * cst K y
lemma Z_red (x y : K) : Red (Z x y) 1 := by
  simpa [Z] using Red.one.add ((Red.var.mul (Red.const x)).mul (Red.const y))
lemma Z_ne (x y : K) : Z x y ≠ 0 := fun e => one_ne_zero ((Z_red x y).at_zero e)

include A in
lemma red_pole (hu : Function.Injective u) (low : Low J) (hs : ∀ r, s r ≠ 0)
    (r) (j : Fin 4) (t) :
    Red ((c * φ (D1 U (s r) (s t))) * cst K (s r) / δ K) (topH s J r t) := by
  let x := δ K * cst K (s r)
  have nx : x ≠ 0 := mul_ne_zero δ_ne ((_root_.map_ne_zero (cst K)).mpr (hs r))
  have rx : Red x 0 := by simpa [x] using Red.var.mul (Red.const (s r))
  have sum : Red (∑ p : Fin 4, x ^ (3-p.val) * inc K (P p r j t)) (topH s J r t) := by
    have a := Red.sum (S:=univ) (fun p : Fin 4 => (rx.pow (3-p.val)).mul (Red.poly (P p r j t)))
    simpa [Fin.sum_univ_succ,initial_top A hu low] using a
  have eq : x^3 * (∑ p : Fin 4, x⁻¹ ^ p.val * inc K (P p r j t)) =
      ∑ p : Fin 4, x ^ (3-p.val) * inc K (P p r j t) := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_assoc,inv_pow,← pow_sub₀ _ nx (show p.val ≤ 3 by omega)]
  have e : (c * φ (D1 U (s r) (s t))) * cst K (s r) / δ K =
      (∑ p : Fin 4, x ^ (3-p.val) * inc K (P p r j t)) / Z (u j) (s t) ^ 3 := by
    rw [A.pole r j t,← eq]
    unfold Z x
    field_simp [δ_ne]
  rw [e]
  simpa using sum.div ((Z_red (u j) (s t)).pow 3) (by simp)

#print axioms red_pole
end
end Harborth.BasePaper.Spoke.Four
