import CubicStarRed
import CubicStarInterp

/-! K567, §6, (cstar). The same normalized fraction produces the leading
coefficient on every off-diagonal sample. No nonzero assumption on its
residue is needed. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.ParallelSmallOdd Pencil Coupled Extract NoPole Finset
noncomputable section
variable {K : Type} [Field K] {h : ℕ}
set_option maxHeartbeats 1800000

lemma endpoint (t s y v b c : K) (x : Fin 8 → K) (nt : t ≠ 0) (ns : s ≠ 0) (ny : y ≠ 0) :
    c*t^7*s^12*y^5*((∏ j, ((t*s)⁻¹ + x j))*((t*s)⁻¹+(t*y)⁻¹)*b*(v+(t*y)⁻¹)^4) =
      (c*b/t^6) * ((s+y)*s^3*((∏ j, (1+t*s*x j))*(1+t*y*v)^4)) := by
  have e : ∏ j, ((t*s)⁻¹ + x j) = (∏ j, (1+t*s*x j)) / (t*s)^8 := by
    simp_rw [show ∀ j, (t*s)⁻¹ + x j = (1+t*s*x j)/(t*s) by intro j; field_simp]
    rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [e, show (t*s)⁻¹+(t*y)⁻¹ = (s+y)/(t*s*y) by field_simp; ring,
    show v+(t*y)⁻¹ = (1+t*y*v)/(t*y) by field_simp; ring]
  field_simp

lemma unique {A : Fr K} {x y : K} (r : Red A x) (t : Red A y) : x = y := by
  have e := r.add ((Red.const (-1)).mul t)
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg] using e.at_zero (by simp)

variable {G : Grid K 11 8} {A B : MatrixU K 5 4 h} {C : EvenStage.Coeff K 5 4 3}
    {φ : K →+* Fr K} {c : Fr K} {b : K}

theorem cstar [CharP K 2]
    (hs : ∀ i, G.s i ≠ 0) (ht : ∀ j, G.t j ≠ 0)
    (fs : ∀ i, φ (G.s i) = (δ K * cst K (G.s i))⁻¹) (ft : ∀ j, φ (G.t j) = cst K (G.t j))
    (act : Active 3 B)
    (coef : ∀ p q, Red (c * φ (A p q) * scale K p * scale K q) (B p q))
    (fac : ∀ u s v y, initial B u s v y = (u+v)*(s+y)*EvenStage.eval C u s v y)
    (scalar : ∀ r x y, x ≠ 0 → x+y ≠ 0 →
      highest A 3 r x y = (∏ j, (r + G.t j)) * (r+y) * b) :
    ∃ w : K, ∀ s v y, top C s v y = w*s^3 := by
  have rd (i : Fin 11) (j : Fin 8) (k : Fin 11) (ik : i ≠ k) :
      Red (c*φ b/δ K^6) (top C (G.s i) (G.t j) (G.s k)/(G.s i)^3) := by
    have n := add_ne (G.hs.ne ik)
    have n' : G.t j + G.s k ≠ 0 := by
      rw [← CharTwo.sub_eq_add]
      exact sub_ne_zero.mpr (G.diff k j).symm
    have r := red_raw act coef (hs i) (ht j) (hs k) (fs i) (ft j) (fs k) n'
    rw [scalar _ _ _ (ht j) n',top_eq G.ht act fac] at r
    simp only [map_mul,map_prod,map_add,map_pow,fs,ft] at r
    have nz (k) := (map_ne_zero_iff _ (cst K).injective).mpr (hs k)
    rw [endpoint _ _ _ _ _ _ (fun l => cst K (G.t l)) δ_ne (nz i) (nz k)] at r
    have unit (p q : K) : Red (1 + δ K * cst K p * cst K q) 1 := by
      simpa using Red.one.add ((Red.var.mul (Red.const p)).mul (Red.const q))
    have eu : Red (∏ l, (1 + δ K * cst K (G.s i) * cst K (G.t l))) 1 := by
      simpa only [prod_const_one] using (Red.prod (S:=univ) (fun l _ => unit (G.s i) (G.t l)))
    have f := (((Red.const (G.s i)).add (Red.const (G.s k))).mul ((Red.const (G.s i)).pow 3)).mul
      (eu.mul ((unit (G.s k) (G.t j)).pow 4))
    have fn : (G.s i+G.s k)*(G.s i)^3*(1*1^4) ≠ 0 := by
      simpa using mul_ne_zero n (pow_ne_zero 3 (hs i))
    have e := r.div f fn
    rw [mul_div_cancel_right₀ _ (mt f.at_zero fn)] at e
    simpa only [one_pow,mul_one,mul_div_mul_left _ _ n] using e
  refine ⟨top C (G.s 0) (G.t 0) (G.s 1) / (G.s 0)^3,interpolate G.hs G.ht ?_⟩
  intro i j k ik
  exact (div_eq_iff (pow_ne_zero _ (hs i))).mp (unique (rd i j k ik) (rd 0 0 1 (by decide)))

#print axioms cstar
end
end Harborth.BasePaper.Spoke.Cubic
