import FourColumnBoundaryPole

namespace Harborth.BasePaper.Spoke.Four
open Harborth.BasePaper.Spoke.NoPole Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.FourColumn Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}
variable {h : ℕ} {U : I a h → I a h → K} {s : Fin (2*a+1) → K} {T u : Fin 4 → K}
  {φ : K →+* Fr K} {c : Fr K} {P : Coefs K a} {J : NoPole.Tensor K a 2}
  (A : Reduced U s T u φ c P J)

variable [CharP K 2]
include A

lemma rowWeight (r : Fin (2*a+1)) :
    φ (den s r)⁻¹ = cst K (lagrangeWeight s r) := by
  simp only [wt_den,map_inv₀,den,map_prod,map_add,A.rows]

lemma colPower (hu : ∀ i, u i ≠ 0) (j : Fin 4) (q : ℕ) (hq : q ≤ 2) :
    φ (den T j)⁻¹ * φ (T j) ^ (2-q) =
      δ K ^ (1+q) * cst K (W u) * cst K (lagrangeWeight u j * u j ^ q) := by
  rw [colWeight φ u T A.cols hu,A.cols]
  have hq' : 1+q+(2-q) = 3 := by omega
  have hu' : q+(2-q) = 2 := by omega
  have nu : cst K (u j) ≠ 0 := (_root_.map_ne_zero _).mpr (hu j)
  rw [map_mul,map_mul,map_pow,map_mul,map_pow,inv_pow,mul_pow,← hq',pow_add,
    show (cst K (u j))^2 = (cst K (u j))^q * (cst K (u j))^(2-q) by rw [← pow_add,hu']]
  field_simp [δ_ne]

lemma gridFactor (hu : ∀ i, u i ≠ 0) (j : Fin 4) (r : Fin (2*a+1)) (q : ℕ) (hq : q ≤ 1) :
    φ (den T j)⁻¹ * φ (T j) ^ (1-q) * φ (T j + s r)⁻¹ =
      δ K ^ (3+q) * cst K (W u) * cst K (lagrangeWeight u j * u j ^ q) *
        (cst K (u j))^2 / Z (u j) (s r) := by
  have nu : cst K (u j) ≠ 0 := (_root_.map_ne_zero _).mpr (hu j)
  have inv : φ (T j + s r)⁻¹ = δ K * cst K (u j) / Z (u j) (s r) := by
    rw [map_inv₀,map_add,A.rows,A.cols]
    have e : (δ K * cst K (u j))⁻¹ + cst K (s r) = Z (u j) (s r) / (δ K * cst K (u j)) := by
      unfold Z; field_simp [δ_ne]
    rw [e,inv_div]
  rw [show 1-q = 2-(q+1) by omega,colPower A hu j (q+1) (by omega),inv,pow_succ (u j),
    ← mul_assoc (lagrangeWeight u j),map_mul,show 3+q = 1+(q+1)+1 by omega,pow_succ]
  ring

#print axioms gridFactor
end
end Harborth.BasePaper.Spoke.Four
