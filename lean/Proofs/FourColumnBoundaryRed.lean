import SpokeDeltaReduce
import FourColumnDescentShape
import SpokeBalanceFill

namespace Harborth.BasePaper.Spoke.Four
open Harborth.BasePaper.Spoke.NoPole Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.FourColumn Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}

def W (u : Fin 4 → K) := ∏ j, u j
lemma W_ne {u : Fin 4 → K} (hu : ∀ j, u j ≠ 0) : W u ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => hu _

variable [CharP K 2]
lemma wt_den (x : Fin n → K) (i) : lagrangeWeight x i = (den x i)⁻¹ := by
  simp [lagrangeWeight,den,CharTwo.sub_eq_add]

omit [CharP K 2] in
lemma inv_den (u : Fin 4 → K) (hu : ∀ j, u j ≠ 0) (i : Fin 4) :
    den (fun j => (u j)⁻¹) i = den u i / (u i ^ 2 * W u) := by
  have e (j) : (u i)⁻¹ + (u j)⁻¹ = (u i + u j) / (u i * u j) := by
    field_simp [hu]; ring
  unfold den
  simp_rw [e]
  rw [prod_div_distrib,prod_mul_distrib,prod_const]
  have h : (univ.erase i).card = 3 := by simp
  rw [h,show W u = u i * ∏ j ∈ univ.erase i, u j by exact (mul_prod_erase _ _ (mem_univ i)).symm]
  ring

variable (φ : K →+* Fr K) (u T : Fin 4 → K)
  (ht : ∀ i, φ (T i) = (δ K * cst K (u i))⁻¹)
  (hu : ∀ i, u i ≠ 0)

include ht hu in
lemma colWeight (i : Fin 4) :
    φ (den T i)⁻¹ = δ K ^ 3 * cst K (W u * lagrangeWeight u i * u i ^ 2) := by
  have e : φ (den T i) = (δ K)⁻¹ ^ 3 * cst K (den (fun j => (u j)⁻¹) i) := by
    unfold den
    simp only [map_prod,map_add,ht,mul_inv,map_inv₀,← mul_add,prod_mul_distrib,prod_const]
    simp
  rw [map_inv₀,e,inv_den u hu,wt_den]
  simp only [map_mul,map_pow,map_inv₀,mul_inv,inv_pow,inv_inv,div_eq_mul_inv]
  ring

include ht hu in
lemma terminalWeight (s : Fin n → K) (hs : ∀ i, φ (s i) = cst K (s i)) (r : Fin n) :
    Red (φ (den (Sum.elim s T) (.inl r))⁻¹ / δ K ^ 4) (lagrangeWeight s r * W u) := by
  let f (j : Fin 4) := δ K * cst K (s r) + (cst K (u j))⁻¹
  have e : φ (den s r) = cst K (den s r) := by simp [den,hs]
  have z (j) : δ K * φ (s r + T j) = f j := by
    rw [map_add,hs,ht,mul_inv,mul_add,← mul_assoc,mul_inv_cancel₀ δ_ne,one_mul]
  have p : (∏ j, f j) = δ K ^ 4 * φ (∏ j, (s r + T j)) := by
    simp_rw [← z]
    rw [prod_mul_distrib,prod_const,map_prod]
    simp
  have R : Red (∏ j, f j) (W u)⁻¹ := by
    rw [W,← prod_inv_distrib]
    apply Red.prod
    intro j _
    simpa [f] using ((Red.var.mul (Red.const (s r))).add ((Red.const (u j)).inv (hu j)))
  have h := (Red.const (den s r)⁻¹).mul (R.inv (inv_ne_zero (W_ne hu)))
  rw [p,inv_inv,map_inv₀] at h
  rw [denL,map_inv₀,map_mul,e,wt_den]
  simpa only [mul_inv,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h

#print axioms terminalWeight
#print axioms colWeight
end
end Harborth.BasePaper.Spoke.Four
