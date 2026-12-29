import FourColumnInversionScale
import FourColumnCaps
namespace Harborth.BasePaper.Spoke.Four
open NoPole Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}
variable (φ : K →+* Fr K) (U : I a h → I a h → K)

def mapped (p q : I a h) := φ (U p q)

lemma mapped_raw (x s v y : K) :
    raw (mapped φ U) (φ x) (φ s) (φ v) (φ y) = φ (raw U x s v y) := by
  simp only [raw,mapped,orig,map_sum,map_mul,map_pow,map_div₀,map_add,map_one]

lemma raw_grid (sp : Supported U) (x s v y : K)
    (xs : 1+s/x ≠ 0) (vy : 1+y/v ≠ 0) :
    raw U x s v y = (1+s/x) * (1+y/v) * gridVal U x s v y := by
  rw [raw,gridVal,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases hz : U p q = 0
  · simp [hz]
  obtain ⟨hp,hq⟩ := active (sp p q hz)
  rw [orig_eq p hp x s xs,orig_eq q hq v y vy]
  ring

lemma regular_map [CharP K 2] (ne : U ≠ 0) (sp : Supported U)
    (sym : ∀ p q, U p q = U q p) : ∃ B c, Regular (mapped φ U) B c := by
  let := (RingHom.charP_iff_charP φ 2).mp (inferInstance : CharP K 2)
  apply regularize
  · intro he; apply ne; funext p q
    exact φ.injective ((congrFun (congrFun he p) q).trans (map_zero φ).symm)
  · intro p q hne
    exact sp _ _ (fun e => hne (by rw [mapped,e,map_zero]))
  · intro p q; rw [mapped,mapped,sym]

lemma cst_ne {x : K} (hx : x ≠ 0) : cst K x ≠ 0 :=
  (map_ne_zero_iff _ (cst K).injective).mpr hx

lemma map_factor (x s u : K) (hx : φ x = (δ K * cst K u)⁻¹)
    (hs : φ s = cst K s) :
    φ (1+s/x) = unitFactor (cst K u) (cst K s) := by
  rw [map_add,map_one,map_div₀,hs,hx,div_inv_eq_mul,mul_comm,unitFactor]

lemma reg_grid {B c} (r : Regular (mapped φ U) B c) (sp : Supported U)
    (x s v y u w : K)
    (hx : φ x = (δ K*cst K u)⁻¹) (hs : φ s = cst K s)
    (hv : φ v = (δ K*cst K w)⁻¹) (hy : φ y = cst K y)
    (hu : u ≠ 0) (hw : w ≠ 0) (xs : 1+s/x ≠ 0) (vy : 1+y/v ≠ 0) :
    run B (cst K u) (cst K s) (cst K w) (cst K y) =
      c * cst K u^2 * cst K w^2 * unitFactor (cst K u) (cst K s) *
      unitFactor (cst K w) (cst K y) * φ (gridVal U x s v y) := by
  have rawEq := mapped_raw φ U x s v y
  rw [hx,hs,hv,hy,raw_grid U sp _ _ _ _ xs vy,map_mul,map_mul,
    map_factor φ x s u hx hs,map_factor φ v y w hv hy] at rawEq
  rw [r.exactEq _ _ _ _ (cst_ne hu) (cst_ne hw),rawEq]
  ring

end
end Harborth.BasePaper.Spoke.Four
