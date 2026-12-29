import FamilyRational
import Mathlib.Algebra.MvPolynomial.PDeriv

/- §6 separation: use the degree at the exceptional row node X after
   clearing the row-weight denominator and the denominators of c,ρ. -/
namespace Harborth.Family.Separation

section Detection
open MvPolynomial nonZeroDivisors
variable {k K : Type} [Field k] [CharP k 2] [Field K]
    [Algebra (MvPolynomial (Fin 10) k) K] [IsFractionRing (MvPolynomial (Fin 10) k) K]

/-- The square-weighted cubic moment of a nonzero list of constants
    cannot vanish on independent nodes. Clearing denominators first
    permits ordinary polynomial partial derivatives. -/
theorem oddMoment (A : Fin 10 → k) (u : Fin 10 → K) (j : Fin 10)
    (ha : A j ≠ 0) (hu : u j ≠ 0) :
    ∑ i, (u i)^2 * (algebraMap (MvPolynomial (Fin 10) k) K (X i))^3 *
      algebraMap (MvPolynomial (Fin 10) k) K (C (A i)) ≠ 0 := by
  let f := algebraMap (MvPolynomial (Fin 10) k) K
  have fi := IsFractionRing.injective (MvPolynomial (Fin 10) k) K
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (MvPolynomial (Fin 10) k)⁰ (fun i => u i * f (X i))
  have clear (i : Fin 10) : ∃ p : MvPolynomial (Fin 10) k, f p = f d * (u i * f (X i)) := by
    obtain ⟨p,hp⟩ := hd i
    exact ⟨p,by simpa only [Algebra.smul_def] using hp⟩
  choose p ep using clear
  have dn : f d ≠ 0 := (fi.ne (nonZeroDivisors.ne_zero d.property)).trans_eq (map_zero f)
  have xn : f (X j) ≠ 0 := (fi.ne (X_ne_zero j)).trans_eq (map_zero f)
  have pn : p j ≠ 0 := by
    intro z
    have h := ep j
    rw [z,map_zero] at h
    exact (mul_ne_zero dn (mul_ne_zero hu xn)) h.symm
  intro zero
  have val : ∑ i, p i ^ 2 * X i * C (A i) = 0 := by
    apply fi
    change f _ = f _
    rw [map_sum,map_zero]
    calc
      _ = f d ^ 2 * ∑ i, u i ^ 2 * f (X i)^3 * f (C (A i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul,map_mul,map_pow,ep]; ring
      _ = 0 := by rw [zero,mul_zero]
  have sq (i) : pderiv j ((p i)^2) = 0 := by
    rw [pow_two, Derivation.leibniz,CharTwo.add_self_eq_zero]
  have der := congrArg (pderiv j) val
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at der
  · simp only [Derivation.leibniz,pderiv_C,sq,pderiv_X_self,smul_eq_mul,mul_zero,
      mul_one,zero_add,add_zero] at der
    exact (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 pn)) der
  · intro i _ ij
    simp [Derivation.leibniz,pderiv_X_of_ne ij,sq]

end Detection

open Polynomial
variable {K : Type} [Field K]

/-- The linear combinations in the paper have coefficients over the
    field of the ten other nodes, independent of X. -/
noncomputable def lin (A : Fin 4 → K) (ρ : Fin 4 → K[X]) :=
  ∑ j, C (A j) * ρ j

lemma linBound (A : Fin 4 → K) {ρ : Fin 4 → K[X]} {d : ℕ}
    (h : ∀ j, (ρ j).natDegree ≤ d) : (lin A ρ).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (h j)

lemma linZero (A : Fin 4 → K) : lin A 0 = 0 := by simp [lin]

/-- D is the full weight denominator of degree ten; U i is D times
    the weight of the ith nonexceptional node, of degree nine. -/
structure Weights (K : Type) [Field K] where
  D : K[X]
  U : Fin 10 → K[X]
  degD : D.natDegree = 10
  degU : ∀ i, (U i).natDegree = 9

namespace Weights
variable (w : Weights K)

noncomputable def high (a : K) (A : Fin 10 → K) :=
  X^3 * C a + ∑ i, w.U i ^ 2 * C (A i)

theorem highDegree {a : K} {A : Fin 10 → K}
    (nz : ∑ i, (w.U i).leadingCoeff^2 * A i ≠ 0) :
    (w.high a A).natDegree = 18 := by
  have hd (i) : (w.U i ^ 2).natDegree = 18 := by rw [natDegree_pow,w.degU]
  have hu : (X^3 * C a).natDegree ≤ 3 := (natDegree_mul_C_le _ _).trans (by simp)
  apply le_antisymm
  · apply (natDegree_add_le _ _).trans
    apply max_le (by omega)
    exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_mul_C_le _ _).trans (hd i).le
  · by_contra! bad
    have eq := coeff_eq_zero_of_natDegree_lt bad
    rw [high,coeff_add,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu (by decide)),
      zero_add,finsetSum_coeff] at eq
    apply nz
    convert eq using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_mul_C,← leadingCoeff_pow,leadingCoeff,hd]

noncomputable def low (B : Fin 4 → K) (B' : Fin 10 → Fin 4 → K) (ρ : Fin 4 → K[X]) :=
  w.D * (lin B ρ + ∑ i, w.U i * lin (B' i) ρ)

lemma lowDegree (B : Fin 4 → K) (B' : Fin 10 → Fin 4 → K) {ρ : Fin 4 → K[X]}
    {d : ℕ} (h : ∀ j, (ρ j).natDegree ≤ d) : (w.low B B' ρ).natDegree ≤ d+19 := by
  apply natDegree_mul_le.trans
  rw [w.degD,show d+19 = 10+(9+d) by omega]
  apply Nat.add_le_add_left
  apply (natDegree_add_le _ _).trans
  apply max_le ((linBound B h).trans (by omega))
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (w.degU i).le (linBound _ h))

noncomputable def mid (a : K) (A : Fin 10 → K) := X^4 * C a + ∑ i, w.U i * C (A i)

lemma midDegree (a : K) (A : Fin 10 → K) : (w.mid a A).natDegree ≤ 9 := by
  apply (natDegree_add_le _ _).trans
  apply max_le ((natDegree_mul_C_le _ _).trans (by simp))
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_mul_C_le _ _).trans (w.degU i).le

/-- In characteristic two the sign in the rearranged equations is immaterial.
    All lower terms obtained from applying Λ₀ to (kmom) are collected in
    mid and lin. The other equation is one test of (allmom). -/
theorem separate (c : K[X]) (ρ : Fin 4 → K[X]) (a : K) (A : Fin 10 → K)
    (B : Fin 4 → K) (B' : Fin 10 → Fin 4 → K)
    (b : Fin 4 → K) (F : Fin 4 → Fin 10 → K) (G : Fin 4 → Fin 4 → K)
    (top : c ≠ 0 → ∑ i, (w.U i).leadingCoeff^2 * A i ≠ 0)
    (allmom : c * w.high a A = w.low B B' ρ)
    (kmom : ∀ t, w.D * X * ρ t = c * w.mid (b t) (F t) + w.D * lin (G t) ρ) :
    c = 0 ∧ ρ = 0 := by
  have hn : w.D ≠ 0 := by
    intro z
    have := w.degD
    simp [z] at this
  have rz : ρ = 0 := by
    by_contra nz
    obtain ⟨j,_,h⟩ := Finset.univ.exists_max_image (fun j => (ρ j).natDegree)
      (Finset.univ_nonempty (α := Fin 4))
    have ex : ∃ t, ρ t ≠ 0 ∧ ∀ i, (ρ i).natDegree ≤ (ρ t).natDegree := by
      by_cases ne : ρ j ≠ 0
      · exact ⟨j,ne,fun i => h i (Finset.mem_univ i)⟩
      obtain ⟨t,nt⟩ := Function.ne_iff.mp nz
      refine ⟨t,nt,fun i => ?_⟩
      have u := h i (Finset.mem_univ i)
      simp [not_ne_iff.mp ne] at u
      omega
    obtain ⟨t,nt,ht⟩ := ex
    have bound : c.natDegree ≤ (ρ t).natDegree + 1 := by
      by_cases nc : c = 0
      · simp [nc]
      have he := w.highDegree (a := a) (top nc)
      have nh : w.high a A ≠ 0 := by intro z; simp [z] at he
      have hl := w.lowDegree B B' ht
      rw [← allmom,natDegree_mul nc nh,he] at hl
      omega
    have hi : (w.D * X * ρ t).natDegree ≤ (ρ t).natDegree + 10 := by
      rw [kmom]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · exact natDegree_mul_le.trans (by have := w.midDegree (b t) (F t); omega)
      · exact natDegree_mul_le.trans (by rw [w.degD]; have := linBound (G t) ht; omega)
    rw [natDegree_mul (mul_ne_zero hn X_ne_zero) nt,natDegree_mul_X hn,w.degD] at hi
    omega
  refine ⟨?_,rz⟩
  by_contra nc
  have he := w.highDegree (a := a) (top nc)
  rw [rz] at allmom
  simp [low,linZero,nc] at allmom
  simp [allmom] at he

end Weights
#print axioms oddMoment
#print axioms Weights.separate
end Harborth.Family.Separation
