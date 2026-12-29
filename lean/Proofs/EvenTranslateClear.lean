import EvenTranslateDefs
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

set_option maxHeartbeats 1400000 in
lemma clear_coeffs (φ : K →+* Fr K) (A : Array4 K m n) (ne : A ≠ 0) (ha : Alt4 A) :
    ∃ (B : Array4 K[X] m n) (r : Fr K), B ≠ 0 ∧ Alt4 B ∧
      ∀ i j k l, inc (B i j k l) = r * φ (A i j k l) ∧ (B i j k l ≠ 0 → A i j k l ≠ 0) := by
  classical
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite K[X]⁰
    (fun p : I m × I m × I n × I n => φ (A p.1 p.2.1 p.2.2.1 p.2.2.2))
  have nd : inc (d:K[X]) ≠ 0 := (map_ne_zero_iff _ inc_inj).mpr (nonZeroDivisors.ne_zero d.property)
  have hh (i j k l) : ∃ p : K[X], inc p = inc (d:K[X]) * φ (A i j k l) := by
    obtain ⟨p,hp⟩ := hd (i,j,k,l)
    rw [Algebra.smul_def] at hp
    exact ⟨p,hp⟩
  choose B h using hh
  refine ⟨B,inc (d:K[X]),?_,⟨?_,?_⟩,fun i j k l => ⟨h _ _ _ _,?_⟩⟩
  · intro e
    apply ne
    funext i j k l
    have t := h i j k l
    rw [e] at t
    exact φ.injective (((mul_eq_zero.mp (t.symm.trans (map_zero _))).resolve_left nd).trans
      (map_zero φ).symm)
  · intro i j k l
    apply inc_inj
    rw [h,h,ha.1 i j k l]
  · intro i k
    apply inc_inj
    rw [h,ha.2,map_zero,mul_zero,map_zero]
  · intro H e
    apply H
    apply inc_inj
    rw [h,e,map_zero,mul_zero,map_zero]
end
end Harborth.EvenStage.OrderOne.Shift
