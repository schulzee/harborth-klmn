import CubicStarTop

namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.ParallelSmallOdd Pencil Coupled Extract NoPole Finset
noncomputable section
variable {K : Type} [Field K] {h : ℕ}
set_option maxHeartbeats 1300000

lemma norm_eq (p : Index 5 4 h) (hp : p.k+3=h) {s : Fr K} (hs : s ≠ 0) :
    δ K ^ 7 * s^12 * ((δ K * s)⁻¹)^p.j =
    scale K p * (δ K ^ (7-fx p) * s^(12-p.j)) := by
  have hj := p.hj
  have hk := p.hk
  have e : 7+(p.j-4+p.k) = h+(7-fx p)+p.j := by unfold fx; omega
  have f : 12 = (12-p.j) + p.j := by omega
  rw [scale,inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ (mul_ne_zero δ_ne hs)) (pow_ne_zero _ δ_ne),mul_pow]
  calc
    _ = δ K ^ (7+(p.j-4+p.k)) * s^12 := by rw [pow_add]; ring
    _ = _ := by nth_rw 1 [f]; rw [e,pow_add,pow_add,pow_add]; ring

lemma red_norm (p : Index 5 4 h) (hp : p.k+3=h) {s : K} (hs : s ≠ 0) :
    Red (δ K ^ 7 * cst K s^12 * ((δ K * cst K s)⁻¹)^p.j / scale K p)
      (if fx p = 7 then s^ey p else 0) := by
  rw [norm_eq p hp ((map_ne_zero_iff _ (cst K).injective).mpr hs),
    mul_comm (scale K p),mul_div_cancel_right₀ _ (scale_ne (K:=K) p)]
  have r := (Red.var.pow (7-fx p)).mul ((Red.const s).pow (12-p.j))
  split
  next e =>
    have hj := p.hj
    have he : 12-p.j = ey p := by unfold fx at e; unfold ey; omega
    simpa [e,he] using r
  next e =>
    have t : 7-fx p ≠ 0 := by unfold fx at e ⊢; omega
    simpa only [zero_pow t,zero_mul] using r

variable {A B : MatrixU K 5 4 h} {φ : K →+* Fr K} {c : Fr K}

lemma red_raw (act : Active 3 B)
    (coef : ∀ p q, Red (c * φ (A p q) * scale K p * scale K q) (B p q))
    {s v y : K} (hs : s ≠ 0) (hv : v ≠ 0) (hy : y ≠ 0)
    (fs : φ s = (δ K * cst K s)⁻¹) (fv : φ v = cst K v) (fy : φ y = (δ K * cst K y)⁻¹)
    (n : v+y ≠ 0) :
    Red (c * δ K ^ 7 * cst K s^12 * cst K y^5 *
      φ (highest A 3 s v y * (v+y)^4)) (head7 B s v y) := by
  simp only [highest,head7,sum_mul,map_sum,mul_sum]
  apply Red.sum; intro p
  apply Red.sum; intro q
  split
  next hp =>
    rw [mul_assoc (A p q * s ^ p.j),div_mul_cancel₀ _ (pow_ne_zero 4 n),map_mul,map_mul,map_pow,fs]
    have e := (((coef p q).mul (red_norm p hp hs)).mul
      (slot φ q hv hy fv fy)).mul ((Red.const y).pow 5)
    convert e using 1
    · have sn := scale_ne (K:=K) p
      have tn := scale_ne (K:=K) q
      field_simp
    · split <;> field_simp; simp
  next hp =>
    rw [zero_mul,map_zero,mul_zero]
    by_cases eq : fx p = 7
    · have z : B p q = 0 := by
        by_contra ne
        have := (act p q ne).1
        unfold fx at eq
        omega
      simpa [z] using (Red.zero (K:=K))
    simpa [eq] using (Red.zero (K:=K))

end
end Harborth.BasePaper.Spoke.Cubic
