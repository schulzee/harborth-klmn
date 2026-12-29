import SevenMomentDefs
namespace Harborth.BasePaper.Spoke.SevenMoment
open Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd Harborth.Paper1 Coupled NoPole Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {d h n : ℕ}

def W (u : Fin 7 → K) := ∏ j, u j
lemma W_ne {u : Fin 7 → K} (hu : ∀ j, u j ≠ 0) : W u ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => hu _

variable [CharP K 2]
lemma wt_den (x : Fin n → K) (i) : lagrangeWeight x i = (den x i)⁻¹ := by
  simp [lagrangeWeight,den,CharTwo.sub_eq_add]

omit [CharP K 2] in
lemma inv_den (u : Fin 7 → K) (hu : ∀ j, u j ≠ 0) (i : Fin 7) :
    den (fun j => (u j)⁻¹) i = den u i / (u i ^ 5 * W u) := by
  have e (j) : (u i)⁻¹ + (u j)⁻¹ = (u i + u j) / (u i * u j) := by
    field_simp [hu]; ring
  unfold den
  simp_rw [e]
  rw [prod_div_distrib,prod_mul_distrib,prod_const]
  have h : (univ.erase i).card = 6 := by simp
  rw [h,show W u = u i * ∏ j ∈ univ.erase i, u j by exact (mul_prod_erase _ _ (mem_univ i)).symm]
  ring

variable (φ : K →+* Fr K) (u T : Fin 7 → K)
  (ht : ∀ i, φ (T i) = (δ K * cst K (u i))⁻¹)
  (hu : ∀ i, u i ≠ 0)

include ht hu in
lemma rowWeight (i : Fin 7) :
    φ (den T i)⁻¹ = δ K ^ 6 * cst K (W u * lagrangeWeight u i * u i ^ 5) := by
  have e : φ (den T i) = (δ K)⁻¹ ^ 6 * cst K (den (fun j => (u j)⁻¹) i) := by
    unfold den
    simp only [map_prod,map_add,ht,mul_inv,map_inv₀,← mul_add,prod_mul_distrib,prod_const]
    simp
  rw [map_inv₀,e,inv_den u hu,wt_den]
  simp only [map_mul,map_pow,map_inv₀,mul_inv,inv_pow,inv_inv,div_eq_mul_inv]
  ring

include ht hu in
lemma terminalWeight (s : Fin n → K) (hs : ∀ i, φ (s i) = cst K (s i)) (r : Fin n) :
    Red (φ (den (Sum.elim T s) (.inr r))⁻¹ / δ K ^ 7) (lagrangeWeight s r * W u) := by
  let f (j : Fin 7) := δ K * cst K (s r) + (cst K (u j))⁻¹
  have e : φ (den s r) = cst K (den s r) := by simp [den,hs]
  have z (j) : δ K * φ (s r + T j) = f j := by
    rw [map_add,hs,ht,mul_inv,mul_add,← mul_assoc,mul_inv_cancel₀ δ_ne,one_mul]
  have p : (∏ j, f j) = δ K ^ 7 * φ (∏ j, (s r + T j)) := by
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
  rw [denR,map_inv₀,map_mul,e,wt_den]
  simpa only [mul_inv,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h

include ht hu in
lemma rowPower (j : Fin 7) (q : ℕ) (hq : q ≤ 5) :
    φ (den T j)⁻¹ * φ (T j) ^ (5-q) =
      δ K ^ (1+q) * cst K (W u) * cst K (lagrangeWeight u j * u j ^ q) := by
  rw [rowWeight φ u T ht hu,ht]
  have hq' : 1+q+(5-q) = 6 := by omega
  have hu' : q+(5-q) = 5 := by omega
  have nu : cst K (u j) ≠ 0 := (_root_.map_ne_zero _).mpr (hu j)
  rw [map_mul,map_mul,map_pow,map_mul,map_pow,inv_pow,mul_pow,← hq',pow_add,
    show (cst K (u j))^5 = (cst K (u j))^q * (cst K (u j))^(5-q) by rw [← pow_add,hu']]
  field_simp [δ_ne]


end
end Harborth.BasePaper.Spoke.SevenMoment
