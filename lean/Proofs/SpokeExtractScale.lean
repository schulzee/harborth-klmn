import SpokeNoPoleWitness
import SpokeDeltaReduce
namespace Harborth.BasePaper.Spoke.Extract
open Harborth.ParallelSmallOdd Pencil Coupled NoPole Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}
set_option maxHeartbeats 1600000

def fx (p : Index a d h) := h+p.j-(p.j-d+p.k)
def ey (p : Index a d h) := a+h-(p.j-d+p.k)
def scale (K : Type) [Field K] (p : Index a d h) : Fr K :=
  δ K ^ h / δ K ^ (p.j-d+p.k)

lemma scale_ne (p : Index a d h) : scale K p ≠ 0 :=
  div_ne_zero (pow_ne_zero _ δ_ne) (pow_ne_zero _ δ_ne)

lemma fx_ey_injective {p q : Index a d h} (x : fx p = fx q) (y : ey p = ey q) : p = q := by
  have := p.hk
  have := q.hk
  unfold fx at x
  unfold ey at y
  apply Index.ext <;> omega

lemma slot_eq (p : Index a d h) (u s t : K) (hu : u ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    gg p u (t*s)⁻¹ = t^h / t^(p.j-d+p.k) *
      ((s^a)⁻¹ * (u^fx p * s^ey p) * ((1+t*s*u)^p.k / (1+t*s*u)^h)) := by
  have := p.hk
  have e : (t*s)⁻¹/u + 1 = (1+t*s*u)/(t*s*u) := by field_simp
  unfold gg fx ey
  rw [e,pow_sub₀ _ hu (by omega),pow_sub₀ _ hs (by omega)]
  simp only [div_pow,mul_pow,inv_pow,pow_add]
  field_simp
lemma slot (φ : K →+* Fr K) (p : Index a d h) {u s : K} (hu : u ≠ 0) (hs : s ≠ 0)
    (eu : φ u = cst K u) (es : φ s = (δ K * cst K s)⁻¹) :
    Red (φ (gg p u s) / scale K p) ((s^a)⁻¹ * (u^fx p * s^ey p)) := by
  have e : φ (gg p u s) = gg p (cst K u) (δ K * cst K s)⁻¹ := by
    simp only [gg,map_div₀,map_pow,map_mul,map_add,map_one,eu,es]
  rw [e,slot_eq p _ _ _ ((map_ne_zero_iff _ (cst K).injective).mpr hu)
    ((map_ne_zero_iff _ (cst K).injective).mpr hs) δ_ne]
  change Red (scale K p * _ / scale K p) _
  rw [mul_comm (scale K p),mul_div_cancel_right₀ _ (scale_ne (K:=K) p)]
  have b : Red (1 + δ K * cst K s * cst K u) 1 := by
    simpa using Red.one.add ((Red.var.mul (Red.const s)).mul (Red.const u))
  have r := (((Red.const s).pow a).inv (pow_ne_zero _ hs)).mul
    (((Red.const u).pow (fx p)).mul ((Red.const s).pow (ey p)))
  simpa only [one_pow,div_one,mul_one] using r.mul ((b.pow p.k).div (b.pow h) (by simp))
end
end Harborth.BasePaper.Spoke.Extract
