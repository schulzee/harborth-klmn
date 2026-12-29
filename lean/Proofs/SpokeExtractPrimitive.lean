import SpokeExtractScale
import SpokeKeysDefs
namespace Harborth.BasePaper.Spoke.Extract
open Harborth.ParallelSmallOdd Pencil Coupled NoPole Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}
set_option maxHeartbeats 1600000

def initial (A : MatrixU K a d h) (u s v y : K) :=
  ∑ p, ∑ q, A p q * u^fx p * s^ey p * v^fx q * y^ey q

theorem normalize (A : MatrixU K a d h) (φ : K →+* Fr K)
    (nz : ∃ p q, A p q ≠ 0) (sy : ∀ p q, A p q = A q p) :
    ∃ (B : MatrixU K a d h) (c : Fr K), c ≠ 0 ∧
    (∃ p q, B p q ≠ 0) ∧ (∀ p q, B p q = B q p) ∧ (∀ p q, B p q ≠ 0 → A p q ≠ 0) ∧
    (∀ p q, Red (c * φ (A p q) * scale K p * scale K q) (B p q)) ∧
    ∀ u s v y, u ≠ 0 → s ≠ 0 → v ≠ 0 → y ≠ 0 →
      φ u = cst K u → φ s = (δ K * cst K s)⁻¹ →
      φ v = cst K v → φ y = (δ K * cst K y)⁻¹ →
      Red (c * φ (Keys.gridVal A u s v y)) ((s^a)⁻¹ * (y^a)⁻¹ * initial B u s v y) := by
  let W := fun p q => φ (A p q) * scale K p * scale K q
  have ne : W ≠ 0 := by
    obtain ⟨p,q,hpq⟩ := nz
    intro e
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff φ φ.injective).mpr hpq) (scale_ne p))
      (scale_ne q) (congrFun (congrFun e p) q)
  obtain ⟨P,c,hc,eq,p,q,hpq⟩ := Pencil.primitive_matrix W ne
  let B := fun p q => (P p q).eval 0
  refine ⟨B,c,hc,⟨p,q,by simpa only [B,coeff_zero_eq_eval_zero] using hpq⟩,?_,?_,?_,?_⟩
  · intro i j
    have e : P i j = P j i := by
      apply inc_inj
      rw [eq,eq]
      unfold W
      rw [sy i j]
      ring
    unfold B
    rw [e]
  · intro i j hB hA
    have e : P i j = 0 := by
      apply inc_inj
      rw [eq]
      simp [W,hA]
    exact hB (by simp [B,e])
  · intro i j
    rw [mul_assoc (c * φ (A i j)),mul_assoc c,← mul_assoc (φ (A i j))]
    change Red (c * W i j) _
    rw [← eq]
    exact Red.poly _
  · intro u s v y hu hs hv hy eu es ev ey'
    simp only [Keys.gridVal,initial,map_sum,map_mul,mul_sum]
    apply Red.sum
    intro i
    apply Red.sum
    intro j
    have t := Red.poly (P i j)
    rw [show inc K (P i j) = c * W i j from eq i j] at t
    have r := (t.mul (slot φ i hu hs eu es)).mul (slot φ j hv hy ev ey')
    unfold W at r
    convert r using 1
    · have hi := scale_ne (K:=K) i
      have hj := scale_ne (K:=K) j
      field_simp
    · unfold B
      ring
#print axioms normalize
end
end Harborth.BasePaper.Spoke.Extract
