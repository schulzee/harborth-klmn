import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.Card
import Harborth.Tools.Formula
import Harborth.Tools.Detectors
import Harborth.Tools.Balanced

/-!
# Algebraic tools: Moments
Paper: Section `sec:tools`.
Parts: FamilyMoments, Interpolation, Derivation, MomentDuality, Translate, IsotropicBound. Last
result: `finrank_isotropic_le`.
-/

/-! ### FamilyMoments -/
section
namespace Harborth.Family.Moments
open Polynomial Harborth.Detectors
variable {K : Type} [Field K] {N d : ℕ}

theorem tests (x v : Fin N → K) (h : ∀ k ≤ d, ∑ i, v i * x i ^ k = 0)
    (p : K[X]) (hp : p.natDegree ≤ d) : ∑ i, v i * p.eval (x i) = 0 := by
  simp_rw [eval_eq_sum_range,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have hm := h k (by have := Finset.mem_range.mp hk; omega)
  rw [← mul_zero (p.coeff k),← hm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Given anchored zeros, only the remaining moments
    through N-1-#anchors are needed to force the whole vector to vanish. -/
theorem isolate {x : Fin N → K} (hx : Function.Injective x) (v : Fin N → K)
    (s : Finset (Fin N)) (z : ∀ i ∈ s, v i = 0)
    (h : ∀ k ≤ N-1-s.card, ∑ i, v i * x i ^ k = 0) : ∀ i, v i = 0 := by
  intro i
  by_cases hi : i ∈ s
  · exact z i hi
  let rest := (Finset.univ \ s).erase i
  let p : K[X] := ∏ j ∈ rest, (X - C (x j))
  have hp : p.natDegree ≤ N-1-s.card := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    have mem : i ∈ Finset.univ \ s := by simp [hi]
    have eq : rest.card = N-s.card-1 := by
      rw [show rest = _ from rfl, Finset.card_erase_of_mem mem,Finset.card_sdiff_of_subset
        (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one]
    omega
  have hz := tests x v h p hp
  have nz : p.eval (x i) ≠ 0 := by
    rw [show p = _ from rfl,eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    simpa using sub_ne_zero.mpr (hx.ne (Ne.symm (Finset.mem_erase.mp hj).1))
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hz
  · exact (mul_eq_zero.mp hz).resolve_right nz
  · intro j _ ji
    by_cases hs : j ∈ s
    · rw [z j hs, zero_mul]
    have jr : j ∈ rest := by simp [rest,ji,hs]
    unfold p
    rw [eval_prod,Finset.prod_eq_zero jr (by simp),mul_zero]

end Harborth.Family.Moments
end

/-! ### Interpolation -/
section
namespace Harborth.Interpolation
open Harborth.Detectors Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {N a d L : ℕ}

theorem interpolate_null {x : Fin N → K} (hx : Function.Injective x)
    {b : ℕ} (hb : b+2 ≤ N) (y : Fin N → K)
    (h : ∀ l ≤ N-b-2, ∑ q, lagrangeWeight x q * x q ^ l * y q = 0) :
    ∃ P : K[X], P.natDegree ≤ b ∧ ∀ q, P.eval (x q) = y q := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show b+1 ≤ (univ : Finset (Fin N)).card by simp; omega)
  let P := Lagrange.interpolate s x y
  have hp : P.natDegree ≤ s.card-1 :=
    natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ hx.injOn)
  rw [hs,Nat.add_sub_cancel] at hp
  let v := fun i => lagrangeWeight x i * (y i - P.eval (x i))
  have hz : ∀ i ∈ s, v i = 0 := by
    intro i hi
    unfold v P; rw [Lagrange.eval_interpolate_at_node _ hx.injOn hi, sub_self,mul_zero]
  have hm : ∀ k ≤ N-1-s.card, ∑ i, v i * x i ^ k = 0 := by
    intro k hk
    rw [hs] at hk
    have hd : (P * X^k).natDegree ≤ N-2 :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    have t := sum_lagrange_eq_zero hx (by omega) hd
    calc
      _ = (∑ i, lagrangeWeight x i * x i ^ k * y i) -
          (∑ i, lagrangeWeight x i * (P * X^k).eval (x i)) := by
        rw [← Finset.sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        simp only [v,eval_mul,eval_pow,eval_X]
        ring
      _ = 0 := by rw [h k (by omega),t,sub_zero]
  exact ⟨P,hp,fun i => Eq.symm (sub_eq_zero.mp ((mul_eq_zero.mp
    (Harborth.Family.Moments.isolate hx v s hz hm i)).resolve_left (lagrangeWeight_ne_zero hx i)))⟩

end
end Harborth.Interpolation
end

/-! ### Derivation -/
section
namespace Harborth.Brackets
open Harborth.Detectors Harborth.Tournaments
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n : ℕ} {w : Fin n → K}

theorem d_weight (hw : Function.Injective w) {a : ℕ} (ha : a ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagrangeWeight w i * w i ^ a) (i : Fin n) :
    D (lagrangeWeight w i) = (a:K) * lagrangeWeight w i ^ 2 * w i ^ (a-1) +
      (if a = n then 1 else 0 : K) * lagrangeWeight w i := by
  simpa only [lagWt_eq_lagrangeWeight] using weight_derivative hw ha D
    (by simpa only [lagWt_eq_lagrangeWeight] using act) i

omit [CharP K 2] in
theorem d_const (hw : Function.Injective w) (D : Derivation ℤ K K)
    (h : ∀ i, D (w i) = 0) (i : Fin n) : D (lagrangeWeight w i) = 0 := by
  have z (s : Finset (Fin n)) : D (∏ j ∈ s, (w i - w j)) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih => rw [Finset.prod_insert hk,D.leibniz,ih,map_sub,h,h]; simp
  have nz := lagrangeWeight_ne_zero hw i
  have eq := congrArg D (inv_mul_cancel₀ nz)
  have zi : D ((lagrangeWeight w i)⁻¹) = 0 := by
    rw [lagrangeWeight,inv_inv]
    exact z _
  rw [D.leibniz,zi,smul_eq_mul,smul_zero,add_zero,show D 1 = 0 by simp] at eq
  exact (mul_eq_zero.mp eq).resolve_left (inv_ne_zero nz)

theorem d_sq (D : Derivation ℤ K K) (x : K) : D (x^2) = 0 := by
  rw [sq,D.leibniz,CharTwo.add_self_eq_zero]

theorem d_even {a : ℕ} (hw : Function.Injective w) (ha : 2*a ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagrangeWeight w i * w i ^ (2*a))
    (i j : Fin n) (x : K) :
    D (lagrangeWeight w i * lagrangeWeight w j * w i * x^2) =
    lagrangeWeight w j * (lagrangeWeight w i * w i^a * x)^2 := by
  have dz (p : Fin n) : D (lagrangeWeight w p) =
      (if 2*a=n then 1 else 0 : K) * lagrangeWeight w p := by
    rw [d_weight hw ha D act,Nat.cast_mul, CharP.cast_eq_zero K 2,zero_mul,zero_mul,zero_mul,zero_add]
  have pair : D (lagrangeWeight w i * lagrangeWeight w j) = 0 := by
    rw [D.leibniz,dz,dz,smul_eq_mul,smul_eq_mul]
    rw [show lagrangeWeight w i * ((if 2*a=n then 1 else 0 : K) * lagrangeWeight w j) =
      lagrangeWeight w j * ((if 2*a=n then 1 else 0 : K) * lagrangeWeight w i) by ring,
      CharTwo.add_self_eq_zero]
  rw [D.leibniz,d_sq,D.leibniz,pair,act,mul_comm 2 a,pow_mul]
  simp only [smul_eq_mul]
  ring

theorem d_odd {b : ℕ} (hw : Function.Injective w) (hb : 2*b+1 < n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagrangeWeight w i * w i ^ (2*b+1))
    (j : Fin n) (x : K) :
    D (lagrangeWeight w j * x^2) = (lagrangeWeight w j * w j^b * x)^2 := by
  rw [D.leibniz,d_sq,d_weight hw hb.le D act,Nat.cast_add,Nat.cast_mul,
    CharP.cast_eq_zero K 2,Nat.cast_one,zero_mul,zero_add,Nat.add_sub_cancel,
    if_neg hb.ne,mul_comm 2 b, pow_mul]
  simp only [smul_eq_mul]
  ring

end
end Harborth.Brackets
end

/-! ### MomentDuality -/
section
namespace Harborth.Weights
open Harborth.Detectors Polynomial
noncomputable section
variable {K : Type} [Field K] {n d : ℕ} {u : Fin n → K}

abbrev wt (u : Fin n → K) := lagrangeWeight u

lemma wtMoment (hu : Function.Injective u) (p : ℕ) (hp : p < n) :
    (∑ i, wt u i * u i ^ p) = if p+1 = n then 1 else 0 := by
  split
  · have e := coeff_top_eq_sum_lagrange hu (by omega) (P := X ^ p)
      (by rw [natDegree_X_pow]; omega)
    simpa [wt,coeff_X_pow,show n-1=p by omega] using e.symm
  · simpa [wt] using sum_lagrange_eq_zero hu (by omega) (P := X ^ p)
      (by rw [natDegree_X_pow]; omega)

end
end Harborth.Weights
end

/-! ### Translate -/
section
namespace Harborth.Lists.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

abbrev Fr (K : Type) [Field K] := FractionRing K[X]
abbrev inc : K[X] →+* Fr K := algebraMap _ _
lemma inc_inj : Function.Injective (inc (K:=K)) := IsFractionRing.injective _ _

end
end Harborth.Lists.OrderOne.Shift
end

/-! ### IsotropicBound -/
section
open scoped BigOperators
open Module

namespace Harborth.Detectors

section Barrier

variable {K : Type*} [Field K]

/-- Universal isotropic dimension bound: for any non-degenerate bilinear pairing `B` on a
finite-dimensional vector space `V`, every totally isotropic subspace `W` satisfies
`2 * finrank K W ≤ finrank K V`. -/
theorem finrank_isotropic_le {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : V →ₗ[K] V →ₗ[K] K)
    (hnondeg : ∀ v : V, (∀ u : V, B v u = 0) → v = 0)
    (W : Submodule K V)
    (hiso : ∀ w₁ ∈ W, ∀ w₂ ∈ W, B w₁ w₂ = 0) :
    2 * finrank K W ≤ finrank K V := by
  -- Map `V →ₗ[K] Module.Dual K W` by `v ↦ (w ↦ B v w)`.
  let φ : V →ₗ[K] Module.Dual K W :=
    { toFun := fun v => (B v).comp W.subtype
      map_add' := fun v₁ v₂ => by ext ⟨w, hw⟩; simp
      map_smul' := fun c v => by ext ⟨w, hw⟩; simp }
  -- Step 1: `W ≤ LinearMap.ker φ` by isotropy.
  have hW_le_ker : W ≤ LinearMap.ker φ := by
    intro w hw
    rw [LinearMap.mem_ker]
    ext ⟨w', hw'⟩
    exact hiso w hw w' hw'
  -- Step 2: `finrank (range φ) = finrank W`? Actually we only need `finrank (range φ) ≥ finrank W`?
  -- Even simpler: map `B : V →ₗ[K] Dual K V` is injective by `hnondeg`, hence bijective by finrank;
  -- restricting `Dual K V → Dual K W` is surjective (Wait: `Submodule.dualRestrict_surjective`),
  -- OR even simpler: `finrank (ker φ) + finrank (range φ) = finrank V`, AND `φ` is surjective!
  -- Actually let's prove `Function.Surjective φ` directly via `LinearMap.dualMap_surjective` or
  -- prove `finrank W + finrank (ker φ) ≤ finrank V` via `ker (B.flip)`!
  -- Wait: `W ≤ ker φ` gives `finrank W ≤ finrank (ker φ)`.
  -- And `φ = (W.subtype.dualMap).comp B`!
  -- Since `B : V →ₗ[K] Dual K V` is injective (`hnondeg`) and `finrank V = finrank (Dual K V)`,
  -- `B` is surjective (`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`),
  -- and `W.subtype.dualMap : Dual K V →ₗ[K] Dual K W` is surjective (since `W.subtype` is injective)!
  have hB_inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hnondeg v (fun u => by rw [hv]; rfl)
  have hB_surj : Function.Surjective B := by
    have hfr : finrank K V = finrank K (Module.Dual K V) := (Subspace.dual_finrank_eq).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hB_inj
  have hres_surj : Function.Surjective (W.subtype.dualMap) :=
    LinearMap.dualMap_surjective_iff.mpr W.injective_subtype
  have hφ_eq : φ = W.subtype.dualMap.comp B := by
    ext v ⟨w, hw⟩; rfl
  have hφ_surj : Function.Surjective φ := hφ_eq ▸ hres_surj.comp hB_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : finrank K (LinearMap.range φ) = finrank K W := by
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq]
  have hle_ker : finrank K W ≤ finrank K (LinearMap.ker φ) := Submodule.finrank_mono hW_le_ker
  omega

end Barrier

end Harborth.Detectors
end
