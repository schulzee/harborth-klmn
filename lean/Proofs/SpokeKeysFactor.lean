import SpokeKeysWeight
namespace Harborth.BasePaper.Spoke.Keys
open Harborth.ParallelSmallOdd Harborth.EvenStage Harborth.Paper1
open Harborth.BasePaper.Pencil Harborth.BasePaper.Spoke.NoPole Coupled Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}

lemma exponents (w v z : K) (hw : w ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    {k b f : ℕ} (eq : m+b+k = a+f) :
    (w*v)^(2*a) / v * (z/(w*v))⁻¹ * ((w*v)⁻¹)^m * (z/(w*v))^b / (z/(w*v))^f =
      w^(a+k+1) * v^a * v^k * z^b / z^(f+1) := by
  have hh : (w*v)^(2*a) * (w*v)^f = (w*v)^(a+k) * (w*v)^m * (w*v)^b := by
    rw [← pow_add,← pow_add,← pow_add]; congr 1; omega
  rw [show w^(a+k+1) * v^a * v^k = (w*v)^(a+k) * w by rw [pow_succ,mul_pow,pow_add v]; ring]
  simp only [inv_pow,div_pow,inv_div,pow_succ z]
  field_simp
  linear_combination hh

variable [CharP K 2] (G : Grid K (2*a+1) (2*d))
  (φ : K →+* Fr K)
  (hs : ∀ i, G.s i ≠ 0)
  (fs : ∀ i, φ (G.s i) = (δ K * cst K (G.s i))⁻¹)
  (ft : ∀ j, φ (G.t j) = cst K (G.t j))

def factor (p i) (r k b f : ℕ) :=
  G.base p i * G.t i ^ r * G.s p ^ k * (G.t i+G.s p)^b / (G.t i+G.s p)^f

def scale (k : ℕ) := δ K ^ (a+k+1) * cst K (prodRows G.s)

include hs fs ft in
lemma factor_eq (p i) (r k m b f : ℕ) (eq : m+b+k = a+f) :
    φ (factor G p i r m b f) =
      scale G k * cst K (G.s p)^a * cst K (mon G.s G.t r k p i) *
        unitF G.s G.t p i ^ b / unitF G.s G.t p i ^ (f+1) := by
  have tc : φ (den G.t i)⁻¹ = cst K (lagrangeWeight G.t i) := by
    simp only [← den_lag,map_inv₀,den,map_prod,map_add,ft]
  have ec := exponents (δ K) (cst K (G.s p)) (unitF G.s G.t p i) δ_ne
    ((_root_.map_ne_zero _).mpr (hs p)) (unit_ne _ _) eq
  unfold factor Grid.base
  rw [map_div₀,map_mul,map_mul,map_mul,map_mul,map_mul,row_weight φ hs fs,tc,
    map_inv₀,axis_sum φ hs fs ft,map_pow,map_pow,map_pow,map_pow,ft,fs,axis_sum φ hs fs ft]
  unfold scale mon axis
  simp only [map_mul,map_pow]
  simp only [div_eq_mul_inv] at ec ⊢
  linear_combination (cst K (prodRows G.s) * cst K (lagrangeWeight G.s p) *
    cst K (lagrangeWeight G.t i) * cst K (G.t i)^r) * ec

#print axioms factor_eq
end
end Harborth.BasePaper.Spoke.Keys
