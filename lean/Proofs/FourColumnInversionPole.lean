import FourColumnInversionMap
namespace Harborth.BasePaper.Spoke.Four
open NoPole Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}
variable (φ : K →+* Fr K) (U : I a h → I a h → K)

lemma mapped_supported (sp : Supported U) : Supported (mapped φ U) :=
  fun p q ne => sp p q (fun e => ne (by rw [mapped,e,map_zero]))

lemma mapped_D1 (r y : K) :
    D1 (mapped φ U) (φ r) (φ y) = φ (D1 U r y) := by
  simp only [D1,mapped,map_sum,map_mul,map_pow,apply_ite φ,map_zero]

lemma pole_vanish [CharP K 2] {B c} (reg : Regular (mapped φ U) B c) (sp : Supported U)
    (s : Fin (2*a+1) → K) (hs : Function.Injective s)
    (t u v y : K) (hu : u ≠ 0) (hv : v ≠ 0) (ft : φ t = (δ K*cst K u)⁻¹)
    (hz : ∀ i, D1 U t (s i) = 0) :
    run B (cst K u) (δ K*cst K u)⁻¹ (cst K v) (cst K y) = 0 := by
  let := (RingHom.charP_iff_charP φ 2).mp (inferInstance : CharP K 2)
  have e := D1_vanish (mapped φ U) (mapped_supported φ U sp) (φ t)
    (φ ∘ s) (φ.injective.comp hs) (fun i => (mapped_D1 φ U t (s i)).trans
      (by rw [hz,map_zero])) (cst K y)
  rw [ft] at e
  rw [reg.exactEq _ _ _ _ (cst_ne hu) (cst_ne hv),residue _ (mapped_supported φ U sp) _ _ _
    (inv_ne_zero (mul_ne_zero δ_ne (cst_ne hu))) (inv_ne_zero (mul_ne_zero δ_ne (cst_ne hv))),
    e,mul_zero,mul_zero]

lemma pole_value [CharP K 2] {B c} (reg : Regular (mapped φ U) B c) (sp : Supported U)
    (s t v y : K) (hs : s ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0)
    (fs : φ s = cst K s) (ft : φ t = (δ K*cst K v)⁻¹) (fy : φ y = cst K y)
    (ty : 1+y/t ≠ 0) :
    c * φ (D1 U s y) =
    δ K^2 * (δ K*cst K s)^2 *
      run B (δ K*cst K s)⁻¹ (cst K s) (cst K v) (cst K y) /
      (1+δ K*cst K v*cst K y)^3 := by
  have hd := δ_ne (K:=K)
  have hn := cst_ne hs
  have hp := cst_ne hv
  have e : (δ K * (δ K*cst K s)⁻¹)⁻¹ = cst K s := by field_simp
  have r := mapped_raw φ U s s t y
  rw [fs,ft,fy,residue U sp _ _ _ hs ht,map_mul,map_mul,map_pow,map_pow,
    map_factor φ t y v ft fy,ft] at r
  have nz := (map_ne_zero_iff _ φ.injective).mpr ty
  rw [map_factor φ t y v ft fy] at nz
  rw [reg.exactEq _ _ _ _ (inv_ne_zero (mul_ne_zero hd hn)) hp,e,r,
    show 1+δ K*cst K v*cst K y = unitFactor (cst K v) (cst K y) from rfl]
  field_simp

end
end Harborth.BasePaper.Spoke.Four
