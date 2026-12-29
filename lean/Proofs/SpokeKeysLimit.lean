import SpokeKeysFactor
import SpokeKeysLift
namespace Harborth.BasePaper.Spoke.Keys
open Harborth.ParallelSmallOdd Harborth.EvenStage Harborth.Paper1
open Harborth.BasePaper.Pencil Harborth.BasePaper.Spoke.NoPole Coupled Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}

variable [CharP K 2] (G : Grid K (2*a+1) (2*d))
  (φ : K →+* Fr K)
  (hs : ∀ i, G.s i ≠ 0)
  (fs : ∀ i, φ (G.s i) = (δ K * cst K (G.s i))⁻¹)
  (ft : ∀ j, φ (G.t j) = cst K (G.t j))

omit [CharP K 2] in
include hs in
lemma scale_ne (k : ℕ) : scale G k ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ δ_ne) ((_root_.map_ne_zero _).mpr
    (prod_ne_zero_iff.mpr fun i _ => hs i))

include hs fs ft in
lemma raw_red {A : MatrixU K a d h} {c : Fr K} {V : K → K → K → K → K}
    (red : ∀ r i t j, Red (c * φ (gridVal A (G.t i) (G.s r) (G.t j) (G.s t)))
      (((G.s r)^a)⁻¹ * ((G.s t)^a)⁻¹ * V (G.t i) (G.s r) (G.t j) (G.s t)))
    (x y : Cell a d) (b r t k l : ℕ) (hk : k+b ≤ a) (hl : l ≤ a+b) :
    Red (c / (scale G k * scale G l) * φ (raw G A b r t (a-k-b) (a+b-l) x y))
      (mon G.s G.t r k x.1 x.2 * mon G.s G.t t l y.1 y.2 *
        V (G.t x.2) (G.s x.1) (G.t y.2) (G.s y.1)) := by
  have h (p i r k b f) : Red (cst K (G.s p)^a * cst K (mon G.s G.t r k p i) *
      unitF G.s G.t p i ^ b / unitF G.s G.t p i ^(f+1))
      (G.s p ^a * mon G.s G.t r k p i) := by
    have uu := unit_red (s:=G.s) (u:=G.t) p i
    simpa using ((((Red.const (G.s p)).pow a).mul (Red.const (mon G.s G.t r k p i))).mul
      (uu.pow b)).div (uu.pow (f+1)) (by simp)
  have H := ((h x.1 x.2 r k b 0).mul (h y.1 y.2 t l 0 b)).mul (red x.1 x.2 y.1 y.2)
  rw [show raw G A b r t (a-k-b) (a+b-l) x y =
    factor G x.1 x.2 r (a-k-b) b 0 * factor G y.1 y.2 t (a+b-l) 0 b *
    gridVal A (G.t x.2) (G.s x.1) (G.t y.2) (G.s y.1) by simp [raw,factor],
    map_mul φ,map_mul φ,factor_eq G φ hs fs ft _ _ _ k _ _ _ (by omega),
    factor_eq G φ hs fs ft _ _ _ l _ _ _ (by omega)]
  convert H using 1
  · field_simp [scale_ne G hs,unit_ne]
  · field_simp [hs]

#print axioms raw_red
end
end Harborth.BasePaper.Spoke.Keys
