import PencilTransfer
import Mathlib.RingTheory.Localization.Integer

/-! Primitive polynomial kernel representatives for a finite alternating
matrix tested against any family of polynomial vectors. -/
namespace Harborth.BasePaper.Pencil
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K I J : Type} [Field K] [Fintype I]

theorem primitive_matrix (A : I → I → FractionRing K[X]) (ne : A ≠ 0) :
    ∃ (B : I → I → K[X]) (c : FractionRing K[X]), c ≠ 0 ∧
    (∀ i j, algebraMap K[X] _ (B i j) = c * A i j) ∧
    (∃ i j, (B i j).coeff 0 ≠ 0) := by
  classical
  let φ := algebraMap K[X] (FractionRing K[X])
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite K[X]⁰
    (fun x : I × I => A x.1 x.2)
  have ds : φ d ≠ 0 := by
    rw [map_ne_zero_iff _ hinj]
    exact nonZeroDivisors.ne_zero d.property
  have h (i j : I) : ∃ p : K[X], φ p = φ d * A i j := by
    obtain ⟨p,hp⟩ := hd (i,j)
    rw [Algebra.smul_def] at hp
    exact ⟨p,hp⟩
  choose P hp using h
  have nz : ∃ k, ∃ i j, (P i j).coeff k ≠ 0 := by
    by_contra! hz
    apply ne
    funext i j
    have p : P i j = 0 := by ext k; simp [hz]
    exact (mul_eq_zero.mp ((hp i j).symm.trans (by rw [p,map_zero]))).resolve_left ds
  let n := Nat.find nz
  have dv (i j) : X ^ n ∣ P i j := by
    rw [X_pow_dvd_iff]
    intro k hk
    by_contra hn
    exact Nat.find_min nz hk ⟨i,j,hn⟩
  choose B hb using dv
  have fx : φ (X ^ n) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj]
    exact pow_ne_zero _ X_ne_zero
  refine ⟨B, φ d / φ (X ^ n), div_ne_zero ds fx, ?_, ?_⟩
  · intro i j
    have e := hp i j
    rw [hb,map_mul] at e
    rw [div_mul_eq_mul_div,eq_div_iff fx,mul_comm]
    exact e
  · obtain ⟨i,j,hij⟩ := Nat.find_spec nz
    refine ⟨i,j,?_⟩
    change (P i j).coeff n ≠ 0 at hij
    rw [hb,coeff_X_pow_mul'] at hij
    simpa using hij

theorem clear_matrix (A : I → I → FractionRing K[X]) (ne : A ≠ 0)
    (sym : ∀ i j, A i j = A j i) (diag : ∀ i, A i i = 0)
    (v w : J → I → K[X])
    (tests : ∀ u, ∑ i, ∑ j, A i j * algebraMap K[X] _ (v u i) *
      algebraMap K[X] _ (w u j) = 0) :
    ∃ B : I → I → K[X], (∃ i j, (B i j).coeff 0 ≠ 0) ∧
      (∀ i j, B i j = B j i) ∧ (∀ i, B i i = 0) ∧
      (∀ u, ∑ i, ∑ j, B i j * v u i * w u j = 0) := by
  obtain ⟨B,c,_,e,h⟩ := primitive_matrix A ne
  have inj := IsFractionRing.injective K[X] (FractionRing K[X])
  refine ⟨B,h,?_,?_,?_⟩
  · intro i j
    apply inj
    rw [e,e,sym]
  · intro i
    apply inj
    rw [e,diag,mul_zero,map_zero]
  · intro u
    apply inj
    simp only [map_sum,map_mul,e,map_zero]
    rw [← mul_zero c,← tests u]
    simp only [Finset.mul_sum,mul_assoc]

#print axioms clear_matrix
end
end Harborth.BasePaper.Pencil
