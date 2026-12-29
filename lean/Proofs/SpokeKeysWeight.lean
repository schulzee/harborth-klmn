import SpokeKeysDefs
namespace Harborth.BasePaper.Spoke.Keys
open Harborth.ParallelSmallOdd Harborth.EvenStage Harborth.Paper1
open Harborth.BasePaper.Pencil Harborth.BasePaper.Spoke.NoPole Coupled Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}

def prodRows (s : Fin (2*a+1) → K) := ∏ i, s i
def axis (s : Fin (2*a+1) → K) (p) := δ K * cst K (s p)
def unitF (s : Fin (2*a+1) → K) (u : Fin (2*d) → K) (p i) :=
  1 + axis s p * cst K (u i)

variable {s : Fin (2*a+1) → K} {u : Fin (2*d) → K} (φ : K →+* Fr K)
    (hs : ∀ i, s i ≠ 0) (fs : ∀ i, φ (s i) = (δ K * cst K (s i))⁻¹)

include hs in
lemma row_inv (p) :
    den (fun j => (s j)⁻¹) p = den s p * s p / (s p ^ (2*a) * prodRows s) := by
  have e (j) : (s p)⁻¹ + (s j)⁻¹ = (s p + s j) / (s p * s j) := by
    field_simp [hs]; ring
  unfold den
  simp_rw [e]
  rw [prod_div_distrib,prod_mul_distrib,prod_const]
  have card : (univ.erase p).card = 2*a := by simp
  rw [card,show prodRows s = s p * ∏ j ∈ univ.erase p, s j by exact (mul_prod_erase _ _ (mem_univ p)).symm]
  field_simp [hs]

variable [CharP K 2]

lemma den_lag (x : Fin n → K) (i) : (den x i)⁻¹ = lagrangeWeight x i := by
  simp [lagrangeWeight,den,CharTwo.sub_eq_add]

include hs fs in
lemma row_weight (p) :
    φ (den s p)⁻¹ = axis s p ^ (2*a) * cst K (prodRows s * lagrangeWeight s p) /
      cst K (s p) := by
  have e : φ (den s p) = (δ K)⁻¹ ^ (2*a) * cst K (den (fun j => (s j)⁻¹) p) := by
    unfold den
    simp only [map_prod,map_add,fs,mul_inv,map_inv₀,← mul_add,prod_mul_distrib,prod_const]
    simp
  rw [map_inv₀,e,row_inv hs,← den_lag]
  simp only [axis,map_mul,map_pow,map_inv₀,mul_inv,inv_pow,inv_inv,div_eq_mul_inv,mul_pow]
  ring

omit [CharP K 2] in
lemma unit_red (p i) : Red (unitF s u p i) 1 := by
  simpa [unitF,axis] using Red.one.add ((Red.var.mul (Red.const (s p))).mul (Red.const (u i)))

omit [CharP K 2] in
lemma unit_ne (p i) : unitF s u p i ≠ 0 := fun h => one_ne_zero ((unit_red p i).at_zero h)

include hs in
omit [CharP K 2] in
lemma axis_ne (p) : axis s p ≠ 0 :=
  mul_ne_zero δ_ne ((_root_.map_ne_zero _).mpr (hs p))

include hs fs in
omit [CharP K 2] in
lemma axis_sum (ft : ∀ i, φ (u i) = cst K (u i)) (p i) :
    φ (u i + s p) = unitF s u p i / axis s p := by
  rw [map_add,ft,fs]
  change _ + (axis s p)⁻¹ = _
  rw [unitF]
  field_simp [axis_ne hs]; ring

#print axioms row_weight
end
end Harborth.BasePaper.Spoke.Keys
