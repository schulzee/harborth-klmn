/-
# Conjecture D at `e₂ = 2` for All `N = 4s + 8` (`s ≥ 0`) and `N = 4s + 7` (`s ≥ 1`)
# + Universal Exact Seidel-Switching Invariance

This file formalizes (with zero `sorry`, zero `native_decide`, zero custom axioms):
1. **Universal Exact Seidel-Switching Invariance (`b3_seidel_invariant`):**
   For every `N ≥ 5`, `e₁, e₂ ≥ 1` with `e₁ + e₂ + 3 = N`, every tournament `L` on `Fin N`,
   every subset `A : Finset (Fin N)`, every char-2 field `K`, and every injective `w : Fin N → K`:
   `b3Mat (seidelSwitch L A) w (e₁ - 1) (e₂ - 1) = b3Mat L w (e₁ - 1) (e₂ - 1)` entry-for-entry.
2. **Lemma 0.3 (`det_hankelBorder_exact`, `det_hankelBorder_ne_zero`):**
   Exact formula `det M(U; v) = V(U)⁻¹ * det_F2 [1_U | v]` on `|U| = m + 1` in char 2,
   plus a reusable `GenField` specialization bridge.
3. **Shared Two-Target Asymmetric Split-Box Limit (`two_target_split_box_limit_asym`),
   Codim-2 `∞`-Reduction (`codim2_bdy_inf_reduction`), & Block-Triangular `t → ∞` Reduction
   (`block_tri_t_infty_reduction`).**
4. **Theorem 1.22 (`conjd_4s_plus_8`, ALL `s ≥ 0`, i.e. `N = 8, 12, 16, 20, ...`):**
   `B_{4s + 8, L}` on `P_{4s + 3, 2}` is non-degenerate over BOTH `𝔽₂(w)` AND `ℚ(w)`.
5. **Lemma 2.1 (`b1_b3_discrepancy_lemma`) & Theorem 1.23 (`conjd_4s_plus_7`, ALL `s ≥ 1`,
   i.e. `N = 11, 15, 19, 23, ...`):**
   `B_{4s + 7, L}` on `P_{4s + 2, 2}` is non-degenerate over BOTH `𝔽₂(w)` AND `ℚ(w)`.
-/

import LaurentCoalescing
import G4CycleParityThm112

namespace Harborth.Paper2

open scoped BigOperators Matrix

/-! ### Section 1: Universal Exact Seidel-Switching Invariance of `B^{(3)}` in Char 2 -/

section SeidelInvariance

/-- Single-vertex Seidel switch: reverses every arc incident to `v`. -/
def seidelSwitchSingle {V : Type*} [DecidableEq V] (L : Tournament V) (v : V) : Tournament V where
  adj p q := if p = q then 0 else if p = v ∨ q = v then L.adj p q + 1 else L.adj p q
  irrefl p := by simp
  complete p q hpq := by
    simp only [if_neg hpq, if_neg hpq.symm]
    by_cases h : p = v ∨ q = v
    · have h' : q = v ∨ p = v := h.symm
      rw [if_pos h, if_pos h']
      have hc := L.complete p q hpq
      have : (L.adj p q + 1) + (L.adj q p + 1) = (L.adj p q + L.adj q p) + (1 + 1) := by ring
      rw [this, hc]; decide
    · have h' : ¬ (q = v ∨ p = v) := fun h' => h h'.symm
      rw [if_neg h, if_neg h']
      exact L.complete p q hpq

/-- General Seidel switch across a vertex cut `(A, V \ A)`: reverses all arcs between `A` and `V \ A`. -/
def seidelSwitch {V : Type*} [DecidableEq V] (L : Tournament V) (A : Finset V) : Tournament V where
  adj p q := if p = q then 0 else if (p ∈ A ↔ q ∈ A) then L.adj p q else L.adj p q + 1
  irrefl p := by simp
  complete p q hpq := by
    simp only [if_neg hpq, if_neg hpq.symm]
    by_cases h : (p ∈ A ↔ q ∈ A)
    · have h' : (q ∈ A ↔ p ∈ A) := h.symm
      rw [if_pos h, if_pos h']
      exact L.complete p q hpq
    · have h' : ¬ (q ∈ A ↔ p ∈ A) := fun h' => h h'.symm
      rw [if_neg h, if_neg h']
      have hc := L.complete p q hpq
      have : (L.adj p q + 1) + (L.adj q p + 1) = (L.adj p q + L.adj q p) + (1 + 1) := by ring
      rw [this, hc]; decide

lemma seidelSwitch_empty {V : Type*} [DecidableEq V] (L : Tournament V) :
    seidelSwitch L ∅ = L := by
  cases L with | mk adj irrefl complete =>
  dsimp only [seidelSwitch]
  congr 1
  funext p q
  simp only [Finset.notMem_empty, iff_self, ↓reduceIte]
  split_ifs with h
  · rw [h]; exact (irrefl q).symm
  · rfl

lemma seidelSwitch_insert {V : Type*} [DecidableEq V] (L : Tournament V) (v : V) (A : Finset V)
    (hv : v ∉ A) :
    seidelSwitch L (insert v A) = seidelSwitchSingle (seidelSwitch L A) v := by
  cases L with | mk adj irrefl complete =>
  dsimp only [seidelSwitch, seidelSwitchSingle]
  congr 1
  funext p q
  by_cases hpq : p = q
  · simp [hpq]
  simp only [if_neg hpq, Finset.mem_insert]
  by_cases hpv : p = v
  · subst hpv
    have hqv : q ≠ p := Ne.symm hpq
    simp only [true_iff, hqv, false_or, or_false, ↓reduceIte, hv, false_iff]
    by_cases hqA : q ∈ A
    · simp only [hqA, not_true_eq_false, ↓reduceIte]
      have : adj p q + 1 + 1 = adj p q + (1 + 1) := by ring
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [this, h11, add_zero]
    · simp [hqA]
  · by_cases hqv : q = v
    · subst hqv
      simp only [hpv, false_or, true_or, iff_true, ↓reduceIte, hv, iff_false, or_true]
      by_cases hpA : p ∈ A
      · simp only [hpA, not_true_eq_false, ↓reduceIte]
        have : adj p q + 1 + 1 = adj p q + (1 + 1) := by ring
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [this, h11, add_zero]
      · simp [hpA]
    · simp [hpv, hqv]

lemma char2_add_cube {K : Type*} [CommRing K] [CharP K 2] (x y : K) :
    (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h3 : (3 : K) = 1 := by
    have : (3 : K) = (2 : K) + 1 := by norm_num
    rw [this, h2, zero_add]
  calc
    (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by ring
    _ = x ^ 3 + 1 * x ^ 2 * y + 1 * x * y ^ 2 + y ^ 3 := by rw [h3]
    _ = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by ring

/-- Helper: `∑ q : Fin N, lagrangeWeight w q * (w v + w q)^3 * w q^d = 0` in char 2 whenever `d + 4 < N`. -/
lemma lagrange_sum_cube_mul_pow_eq_zero {K : Type*} [Field K] [CharP K 2] {N : ℕ}
    {w : Fin N → K} (hw : Function.Injective w) (v : Fin N) {d : ℕ} (hd : d + 4 < N) :
    (∑ q : Fin N, Harborth.Paper1.lagrangeWeight w q * (w v + w q) ^ 3 * w q ^ d) = 0 := by
  have hN : 1 ≤ N := by omega
  have h0 := lagrange_sum_pow_zero hN hw (d := d) (by omega)
  have h1 := lagrange_sum_pow_zero hN hw (d := d + 1) (by omega)
  have h2 := lagrange_sum_pow_zero hN hw (d := d + 2) (by omega)
  have h3 := lagrange_sum_pow_zero hN hw (d := d + 3) (by omega)
  have hexp : ∀ q : Fin N,
      Harborth.Paper1.lagrangeWeight w q * (w v + w q) ^ 3 * w q ^ d =
      w v ^ 3 * (Harborth.Paper1.lagrangeWeight w q * w q ^ d) +
      w v ^ 2 * (Harborth.Paper1.lagrangeWeight w q * w q ^ (d + 1)) +
      w v * (Harborth.Paper1.lagrangeWeight w q * w q ^ (d + 2)) +
      (Harborth.Paper1.lagrangeWeight w q * w q ^ (d + 3)) := fun q => by
    rw [char2_add_cube, pow_succ, pow_succ, pow_succ]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2, h3]
  ring

/-- Single-vertex Seidel invariance of `b3Mat` in characteristic 2. -/
theorem b3_seidel_invariant_single {K : Type*} [Field K] [CharP K 2]
    {N e₁ e₂ : ℕ} (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) (hN : e₁ + e₂ + 3 = N)
    (L : Tournament (Fin N)) (v : Fin N) {w : Fin N → K} (hw : Function.Injective w) :
    b3Mat (seidelSwitchSingle L v) w (e₁ - 1) (e₂ - 1) = b3Mat L w (e₁ - 1) (e₂ - 1) := by
  ext ab cd
  -- Show `(b3Mat L' - b3Mat L) = 0`, i.e., `b3Mat L' + b3Mat L = 0` in char 2!
  suffices hdiff : b3Mat (seidelSwitchSingle L v) w (e₁ - 1) (e₂ - 1) ab cd +
      b3Mat L w (e₁ - 1) (e₂ - 1) ab cd = 0 by
    calc
      b3Mat (seidelSwitchSingle L v) w (e₁ - 1) (e₂ - 1) ab cd
        = b3Mat (seidelSwitchSingle L v) w (e₁ - 1) (e₂ - 1) ab cd +
            (b3Mat L w (e₁ - 1) (e₂ - 1) ab cd + b3Mat L w (e₁ - 1) (e₂ - 1) ab cd) := by
            rw [char2_add_self, add_zero]
      _ = (b3Mat (seidelSwitchSingle L v) w (e₁ - 1) (e₂ - 1) ab cd +
            b3Mat L w (e₁ - 1) (e₂ - 1) ab cd) + b3Mat L w (e₁ - 1) (e₂ - 1) ab cd := by ring
      _ = b3Mat L w (e₁ - 1) (e₂ - 1) ab cd := by rw [hdiff, zero_add]
  simp only [b3Mat, Matrix.of_apply, ← Finset.sum_add_distrib, char2_sub_eq_add]
  have hterm : ∀ p q : Fin N,
      tourEntry (K := K) ((seidelSwitchSingle L v).adj p q) *
        Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
        (w p + w q) ^ 3 * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1) +
      tourEntry (K := K) (L.adj p q) *
        Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
        (w p + w q) ^ 3 * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1) =
      (if p = v then Harborth.Paper1.lagrangeWeight w v * w v ^ (ab.1.1 + cd.2.1) *
          (Harborth.Paper1.lagrangeWeight w q * (w v + w q) ^ 3 * w q ^ (ab.2.1 + cd.1.1)) else 0) +
      (if q = v then Harborth.Paper1.lagrangeWeight w v * w v ^ (ab.2.1 + cd.1.1) *
          (Harborth.Paper1.lagrangeWeight w p * (w v + w p) ^ 3 * w p ^ (ab.1.1 + cd.2.1)) else 0) := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      simp only [char2_add_self, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul]
      by_cases hpv : p = v <;> simp [hpv, char2_add_self]
    · simp only [seidelSwitchSingle, if_neg hpq]
      by_cases hpv : p = v
      · subst hpv
        have hqv : q ≠ p := Ne.symm hpq
        simp only [true_or, ↓reduceIte, hqv, tourEntry_add, tourEntry_one, add_zero]
        have h2 : tourEntry (K := K) (L.adj p q) + 1 + tourEntry (K := K) (L.adj p q) = 1 := by
          rw [add_assoc, add_comm (1 : K), ← add_assoc, char2_add_self, zero_add]
        calc
          (tourEntry (K := K) (L.adj p q) + 1) * Harborth.Paper1.lagrangeWeight w p *
              Harborth.Paper1.lagrangeWeight w q * (w p + w q) ^ 3 *
              w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1) +
            tourEntry (K := K) (L.adj p q) * Harborth.Paper1.lagrangeWeight w p *
              Harborth.Paper1.lagrangeWeight w q * (w p + w q) ^ 3 *
              w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1)
            = (tourEntry (K := K) (L.adj p q) + 1 + tourEntry (K := K) (L.adj p q)) *
                (Harborth.Paper1.lagrangeWeight w p * w p ^ (ab.1.1 + cd.2.1) *
                  (Harborth.Paper1.lagrangeWeight w q * (w p + w q) ^ 3 * w q ^ (ab.2.1 + cd.1.1))) := by ring
          _ = _ := by rw [h2, one_mul]
      · by_cases hqv : q = v
        · subst hqv
          simp only [or_true, ↓reduceIte, hpv, tourEntry_add, tourEntry_one, zero_add]
          have h2 : tourEntry (K := K) (L.adj p q) + 1 + tourEntry (K := K) (L.adj p q) = 1 := by
            rw [add_assoc, add_comm (1 : K), ← add_assoc, char2_add_self, zero_add]
          calc
            (tourEntry (K := K) (L.adj p q) + 1) * Harborth.Paper1.lagrangeWeight w p *
                Harborth.Paper1.lagrangeWeight w q * (w p + w q) ^ 3 *
                w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1) +
              tourEntry (K := K) (L.adj p q) * Harborth.Paper1.lagrangeWeight w p *
                Harborth.Paper1.lagrangeWeight w q * (w p + w q) ^ 3 *
                w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1)
              = (tourEntry (K := K) (L.adj p q) + 1 + tourEntry (K := K) (L.adj p q)) *
                  (Harborth.Paper1.lagrangeWeight w q * w q ^ (ab.2.1 + cd.1.1) *
                    (Harborth.Paper1.lagrangeWeight w p * (w q + w p) ^ 3 * w p ^ (ab.1.1 + cd.2.1))) := by
                  rw [add_comm (w q) (w p)]; ring
            _ = _ := by rw [h2, one_mul]
        · simp only [hpv, hqv, or_self, ↓reduceIte, char2_add_self]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ p : Fin N, ∑ q : Fin N,
      if p = v then Harborth.Paper1.lagrangeWeight w v * w v ^ (ab.1.1 + cd.2.1) *
        (Harborth.Paper1.lagrangeWeight w q * (w v + w q) ^ 3 * w q ^ (ab.2.1 + cd.1.1)) else 0) = 0 := by
    have hs : ∀ p : Fin N, (∑ q : Fin N,
        if p = v then Harborth.Paper1.lagrangeWeight w v * w v ^ (ab.1.1 + cd.2.1) *
          (Harborth.Paper1.lagrangeWeight w q * (w v + w q) ^ 3 * w q ^ (ab.2.1 + cd.1.1)) else 0) = 0 := fun p => by
      by_cases hp : p = v
      · simp only [hp, ↓reduceIte, ← Finset.mul_sum]
        have hd : ab.2.1 + cd.1.1 + 4 < N := by have := ab.2.2; have := cd.1.2; omega
        rw [lagrange_sum_cube_mul_pow_eq_zero hw v hd, mul_zero]
      · simp [hp]
    exact Finset.sum_eq_zero fun p _ => hs p
  have h2 : (∑ p : Fin N, ∑ q : Fin N,
      if q = v then Harborth.Paper1.lagrangeWeight w v * w v ^ (ab.2.1 + cd.1.1) *
        (Harborth.Paper1.lagrangeWeight w p * (w v + w p) ^ 3 * w p ^ (ab.1.1 + cd.2.1)) else 0) = 0 := by
    rw [Finset.sum_comm]
    have hs : ∀ q : Fin N, (∑ p : Fin N,
        if q = v then Harborth.Paper1.lagrangeWeight w v * w v ^ (ab.2.1 + cd.1.1) *
          (Harborth.Paper1.lagrangeWeight w p * (w v + w p) ^ 3 * w p ^ (ab.1.1 + cd.2.1)) else 0) = 0 := fun q => by
      by_cases hq : q = v
      · simp only [hq, ↓reduceIte, ← Finset.mul_sum]
        have hd : ab.1.1 + cd.2.1 + 4 < N := by have := ab.1.2; have := cd.2.2; omega
        rw [lagrange_sum_cube_mul_pow_eq_zero hw v hd, mul_zero]
      · simp [hq]
    exact Finset.sum_eq_zero fun q _ => hs q
  rw [h1, h2, add_zero]

/-- **Universal Exact Seidel-Switching Invariance (`b3_seidel_invariant`):**
For EVERY `N ≥ 5`, `e₁, e₂ ≥ 1` with `e₁ + e₂ + 3 = N`, EVERY tournament `L` on `Fin N`,
EVERY vertex subset `A : Finset (Fin N)`, EVERY char-2 field `K`, and EVERY injective `w : Fin N → K`:
`b3Mat (seidelSwitch L A) w (e₁ - 1) (e₂ - 1) = b3Mat L w (e₁ - 1) (e₂ - 1)` entry-for-entry! -/
theorem b3_seidel_invariant {K : Type*} [Field K] [CharP K 2]
    {N e₁ e₂ : ℕ} (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) (hN : e₁ + e₂ + 3 = N)
    (L : Tournament (Fin N)) (A : Finset (Fin N)) {w : Fin N → K} (hw : Function.Injective w) :
    b3Mat (seidelSwitch L A) w (e₁ - 1) (e₂ - 1) = b3Mat L w (e₁ - 1) (e₂ - 1) := by
  induction A using Finset.induction_on with
  | empty => rw [seidelSwitch_empty]
  | insert v S hv ih =>
    rw [seidelSwitch_insert L v S hv, b3_seidel_invariant_single he₁ he₂ hN _ v hw, ih]

end SeidelInvariance

/-! ### Section 2: Lemma 0.3 (Exact Square Hankel-Border Determinant) & `GenField` Witness Bridge -/

section HankelBorderAndBridge

/-- Square `m × m` Hankel-border matrix `M(U; v)_{r, c} = ∑_{x ∈ U} v_c(x) λ_x^{(U)} w_x^r`. -/
noncomputable def hankelBorderMat {U K : Type*} [Fintype U] [DecidableEq U] [Field K]
    (w : U → K) (m : ℕ) (v : Fin m → U → ZMod 2) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun r c => ∑ x : U, tourEntry (K := K) (v c x) * lagWt w x * w x ^ r.1

/-- `hankelBorderMat w m v` equals `HmatSq w 1 v` reindexed by `finCongr (mul_one m)`. -/
lemma det_hankelBorderMat_eq_det_HmatSq {U K : Type*} [Fintype U] [DecidableEq U] [Field K]
    (w : U → K) (m : ℕ) (v : Fin m → U → ZMod 2) :
    (hankelBorderMat w m v).det = (HmatSq w 1 v).det := by
  let e : Fin (m * 1) ≃ Fin m := finCongr (mul_one m)
  have heq : HmatSq w 1 v = (hankelBorderMat w m v).reindex e.symm e.symm := by
    ext i j
    simp only [HmatSq, Hmat, hankelBorderMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Matrix.of_apply]
    have h1 : (finProdFinEquiv.symm j).1 = e j := by
      apply Fin.ext; change j.1 / 1 = j.1; exact Nat.div_one j.1
    have h2 : (finProdFinEquiv.symm j).2.1 = 0 := by omega
    have hi : (e i).1 = i.1 := rfl
    rw [h1, h2, add_zero, hi]
  rw [heq, Matrix.det_reindex_self]

/-- The `(m + 1) × (m + 1)` augmented binary matrix `[1_U | v₀ | ... | v_{m-1}]` over `ZMod 2`. -/
def augF2Mat {U : Type*} {m : ℕ} (eU : Fin (m + 1) ≃ U) (v : Fin m → U → ZMod 2) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) :=
  Matrix.of fun r c => Fin.cases 1 (fun j => v j (eU r)) c

/-- `AffColIndep v` on `|U| = m + 1` is equivalent to `(augF2Mat eU v).det = 1` over `ZMod 2`. -/
lemma augF2Mat_det_eq_one_of_affColIndep {U : Type*} [Fintype U] {m : ℕ}
    (eU : Fin (m + 1) ≃ U) (v : Fin m → U → ZMod 2) (hInd : AffColIndep v) :
    (augF2Mat eU v).det = 1 := by
  have hne : (augF2Mat eU v).det ≠ 0 := by
    intro h0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨x, hx_ne, hMx⟩
    have hrel : ∀ q : U, (∑ j : Fin m, x j.succ * v j q) + x 0 = 0 := fun q => by
      have hr := congrFun hMx (eU.symm q)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, augF2Mat, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, Equiv.apply_symm_apply, one_mul, Pi.zero_apply] at hr
      rw [add_comm]
      have hcomm : (∑ j : Fin m, v j q * x j.succ) = ∑ j : Fin m, x j.succ * v j q :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rwa [← hcomm]
    rcases hInd (fun j => x j.succ) (x 0) hrel with ⟨hc0, hα0⟩
    apply hx_ne; funext i
    refine Fin.cases hα0 hc0 i
  generalize (augF2Mat eU v).det = z at hne ⊢
  revert z hne; decide

/-- In char 2, `∏ i : Fin n, lagWt (w ∘ e) i = ((Matrix.vandermonde (w ∘ e)).det ^ 2)⁻¹`. -/
lemma prod_lagWt_eq_inv_vandermonde_sq_char2 {K : Type*} [Field K] [CharP K 2] {n : ℕ}
    (x : Fin n → K) :
    (∏ i : Fin n, lagWt x i) = ((Matrix.vandermonde x).det ^ 2)⁻¹ := by
  unfold lagWt
  rw [Finset.prod_inv_distrib, Matrix.det_vandermonde, ← Finset.prod_pow]
  congr 1
  -- Pair off `(i, j)` with `i ≠ j` into `(i < j)` and `(j < i)`, using `x i - x j = x j - x i` in char 2!
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (x i - x j)) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, (x i - x j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hunion : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio]; exact ne_iff_gt_or_lt
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
      Finset.disjoint_left.mpr fun j h1 h2 => lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [char2_sub_eq_add, char2_sub_eq_add, add_comm]
  have h2 : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, (x i - x j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩)
      (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2)⟩)
      (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1))
      (fun q hq => ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2)⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [h1, h2, ← sq, Finset.prod_pow]

/-- **Lemma 0.3 (Exact Square Hankel-Border Determinant in Characteristic 2):**
For `|U| = m + 1`, `eU : Fin (m + 1) ≃ U`, any injective `w : U → K` into a char-2 field `K`,
and any `v : Fin m → U → ZMod 2`:
`(hankelBorderMat w m v).det = (Matrix.vandermonde (w ∘ eU)).det⁻¹ * tourEntry (augF2Mat eU v).det`. -/
theorem det_hankelBorder_exact {U K : Type*} [Fintype U] [DecidableEq U] [Field K] [CharP K 2]
    {m : ℕ} (eU : Fin (m + 1) ≃ U) {w : U → K} (hw : Function.Injective w)
    (v : Fin m → U → ZMod 2) :
    (hankelBorderMat w m v).det =
      (Matrix.vandermonde (w ∘ eU)).det⁻¹ * tourEntry (K := K) (augF2Mat eU v).det := by
  let x : Fin (m + 1) → K := w ∘ eU
  have hx : Function.Injective x := hw.comp eU.injective
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) K := (Matrix.vandermonde x)ᵀ
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.diagonal (lagWt x)
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) K := (augF2Mat eU v).map (ZMod.castHom (dvd_refl 2) K)
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) K := W * D * C
  have hcast : ∀ b : ZMod 2, ZMod.castHom (dvd_refl 2) K b = tourEntry (K := K) b := fun b => by
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 b with rfl | rfl <;> simp [tourEntry]
  -- Compute every entry of `P = W * D * C`:
  have hP_entry : ∀ (r c : Fin (m + 1)),
      P r c = ∑ k : Fin (m + 1), lagWt x k * x k ^ r.1 * tourEntry (K := K) (augF2Mat eU v k c) := fun r c => by
    simp only [P, Matrix.mul_apply, W, D, C, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Matrix.diagonal_apply, Matrix.map_apply, hcast]
    have hdiag : ∀ k : Fin (m + 1),
        (∑ l : Fin (m + 1), x l ^ r.1 * if l = k then lagWt x l else 0) = lagWt x k * x k ^ r.1 := fun k => by
      rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro l _ hlk; simp [hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hdiag]
  -- Column `0` of `P` is `(0, ..., 0, 1)ᵀ` by Lagrange moment identities!
  have hP_col0_lt : ∀ r : Fin m, P r.castSucc 0 = 0 := fun r => by
    rw [hP_entry]
    simp only [Fin.val_castSucc]
    have hsum : (∑ k : Fin (m + 1), lagWt x k * x k ^ r.1 * tourEntry (K := K) (augF2Mat eU v k 0)) =
        ∑ k : Fin (m + 1), Harborth.Paper1.lagrangeWeight x k * x k ^ r.1 :=
      Finset.sum_congr rfl fun k _ => by
        simp [augF2Mat, tourEntry, lagWt_eq_lagrangeWeight]
    rw [hsum]
    exact lagrange_sum_pow_zero (by omega) hx (by omega)
  have hP_col0_last : P (Fin.last m) 0 = 1 := by
    rw [hP_entry]
    simp only [Fin.val_last]
    have hsum : (∑ k : Fin (m + 1), lagWt x k * x k ^ m * tourEntry (K := K) (augF2Mat eU v k 0)) =
        ∑ k : Fin (m + 1), Harborth.Paper1.lagrangeWeight x k * x k ^ ((m + 1) - 1) :=
      Finset.sum_congr rfl fun k _ => by
        simp [augF2Mat, tourEntry, lagWt_eq_lagrangeWeight]
    rw [hsum]
    exact lagrange_sum_pow_top (by omega) hx
  -- Columns `c.succ`, rows `r.castSucc` of `P` equal `hankelBorderMat w m v r c`!
  have hP_body : ∀ (r c : Fin m), P r.castSucc c.succ = hankelBorderMat w m v r c := fun r c => by
    rw [hP_entry]
    simp only [Fin.val_castSucc]
    unfold hankelBorderMat
    simp only [Matrix.of_apply]
    rw [← Equiv.sum_comp eU]
    refine Finset.sum_congr rfl fun k _ => by
      simp only [augF2Mat, Matrix.of_apply, Fin.cases_succ, x, Function.comp_apply, lagWt_reindex]
      ring
  -- Reindex `P` putting `(row last, col 0)` at top-left to get a block lower-triangular matrix!
  let eR : (Unit ⊕ Fin m) ≃ Fin (m + 1) :=
    { toFun := fun | Sum.inl () => Fin.last m | Sum.inr r => r.castSucc
      invFun := Fin.lastCases (Sum.inl ()) (fun r => Sum.inr r)
      left_inv := fun | Sum.inl () => by simp | Sum.inr r => by simp
      right_inv := fun i => Fin.lastCases (by simp) (fun r => by simp) i }
  let eC : (Unit ⊕ Fin m) ≃ Fin (m + 1) :=
    { toFun := fun | Sum.inl () => 0 | Sum.inr c => c.succ
      invFun := Fin.cases (Sum.inl ()) (fun c => Sum.inr c)
      left_inv := fun | Sum.inl () => by simp | Sum.inr c => by simp
      right_inv := fun i => Fin.cases (by simp) (fun c => by simp) i }
  have hP_det_sub : (P.submatrix eR eC).det = P.det := by
    have hcomp : P.submatrix eR eC = (P.submatrix (eC.symm.trans eR) id).reindex eC.symm eC.symm := by
      ext a b; simp
    rw [hcomp, Matrix.det_reindex_self, Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (eC.symm.trans eR)) with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]; simp [char2_neg_eq]
  have hP_blk : P.submatrix eR eC =
      Matrix.fromBlocks (Matrix.of fun _ _ => (1 : K))
        (Matrix.of fun _ c => P (Fin.last m) c.succ) 0 (hankelBorderMat w m v) := by
    ext a b
    cases a with
    | inl _ =>
      cases b with
      | inl _ => exact hP_col0_last
      | inr c => rfl
    | inr r =>
      cases b with
      | inl _ => exact hP_col0_lt r
      | inr c => exact hP_body r c
  have hP_det : P.det = (hankelBorderMat w m v).det := by
    rw [← hP_det_sub, hP_blk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
    simp only [Matrix.of_apply, one_mul]
  rw [← hP_det]
  simp only [P, Matrix.det_mul, W, Matrix.det_transpose, D, Matrix.det_diagonal, C,
    map_det_eq, hcast, prod_lagWt_eq_inv_vandermonde_sq_char2]
  have hV_ne : (Matrix.vandermonde x).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (hx h)
  rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hV_ne, one_mul]

/-- **Lemma 0.3 Corollary:** If `AffColIndep v` on `|U| = m + 1`, then `(hankelBorderMat w m v).det ≠ 0`
for **every** injective `w : U → K` into any char-2 field `K`! -/
theorem det_hankelBorder_ne_zero {U K : Type*} [Fintype U] [DecidableEq U] [Field K] [CharP K 2]
    {m : ℕ} (eU : Fin (m + 1) ≃ U) {w : U → K} (hw : Function.Injective w)
    (v : Fin m → U → ZMod 2) (hInd : AffColIndep v) :
    (hankelBorderMat w m v).det ≠ 0 := by
  rw [det_hankelBorder_exact eU hw v, augF2Mat_det_eq_one_of_affColIndep eU v hInd,
    tourEntry_one, mul_one]
  refine inv_ne_zero ?_
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr fun h => ne_of_gt (Finset.mem_Ioi.mp hj) ((hw.comp eU.injective) h)

/-- Helper: every generic node `genNodes N (ZMod 2) i` is nonzero. -/
lemma genNodes_zmod2_ne_zero (N : ℕ) (i : Fin N) : genNodes N (ZMod 2) i ≠ 0 := by
  intro h0
  have hX0 : (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)) = 0 :=
    IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
  have hc := congrArg (MvPolynomial.eval (fun _ : Fin N => (1 : ZMod 2))) hX0
  simp at hc

/-- **Reusable `GenField` Witness Bridge:**
Given a polynomial matrix `P` over `MvPolynomial (Fin M) (ZMod 2)` whose evaluation at any
injective `w : Fin M → K` (in any char-2 field `K`) equals `c(w) • M(w)` with `c(w) ≠ 0`,
if there exists ANY char-2 field `K₀` and injective `w₀ : Fin M → K₀` with `(M w₀).det ≠ 0`,
then for ANY embedding `ι : Fin M ↪ Fin Ntot`, `(M (genNodes Ntot (ZMod 2) ∘ ι)).det ≠ 0`! -/
theorem genField_det_ne_zero_of_char2_witness {M Ntot : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α (MvPolynomial (Fin M) (ZMod 2)))
    (M_fn : ∀ (K : Type) [Field K] [CharP K 2], (Fin M → K) → Matrix α α K)
    (heval : ∀ (K : Type) [Field K] [CharP K 2] (w : Fin M → K), Function.Injective w →
      ∃ c : K, c ≠ 0 ∧ P.map (MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) K) w) = c • M_fn K w)
    (hwit : ∃ (K₀ : Type) (_ : Field K₀) (_ : CharP K₀ 2) (w₀ : Fin M → K₀),
      Function.Injective w₀ ∧ (M_fn K₀ w₀).det ≠ 0)
    (ι : Fin M ↪ Fin Ntot) :
    letI : CharP (GenField Ntot (ZMod 2)) 2 := charP_genField_zmod2 Ntot
    (M_fn (GenField Ntot (ZMod 2)) (genNodes Ntot (ZMod 2) ∘ ι)).det ≠ 0 := by
  let _ : CharP (GenField Ntot (ZMod 2)) 2 := charP_genField_zmod2 Ntot
  -- Step 1: `P.det ≠ 0` in `MvPolynomial (Fin M) (ZMod 2)`!
  rcases hwit with ⟨K₀, _, _, w₀, hw₀, hdet₀⟩
  rcases heval K₀ w₀ hw₀ with ⟨c₀, hc₀, hmap₀⟩
  have hP_ne : P.det ≠ 0 := by
    intro h0
    let φ₀ : MvPolynomial (Fin M) (ZMod 2) →+* K₀ := MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K₀) w₀
    have h1 := congrArg φ₀ h0
    rw [map_zero, ← map_det_eq] at h1
    have hmap₀' : P.map φ₀ = c₀ • M_fn K₀ w₀ := hmap₀
    rw [hmap₀', Matrix.det_smul] at h1
    exact mul_ne_zero (pow_ne_zero _ hc₀) hdet₀ h1
  -- Step 2: Evaluate `P` at `wG := genNodes Ntot (ZMod 2) ∘ ι`!
  let wG : Fin M → GenField Ntot (ZMod 2) := genNodes Ntot (ZMod 2) ∘ ι
  have hwG : Function.Injective wG := (genNodes_injective Ntot (ZMod 2)).comp ι.injective
  rcases heval (GenField Ntot (ZMod 2)) wG hwG with ⟨cG, hcG, hmapG⟩
  let φG : MvPolynomial (Fin M) (ZMod 2) →+* GenField Ntot (ZMod 2) :=
    MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) (GenField Ntot (ZMod 2))) wG
  -- `φG` factors as `algebraMap ∘ MvPolynomial.rename ι`, which is injective!
  have heval_eq : φG =
      (algebraMap (MvPolynomial (Fin Ntot) (ZMod 2)) (GenField Ntot (ZMod 2))).comp
        (MvPolynomial.rename ι).toRingHom := by
    ext Q
    · have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz2 Q with rfl | rfl <;> simp [φG]
    · simp [φG, wG, genNodes]
  have hren_inj : Function.Injective (MvPolynomial.rename ι : MvPolynomial (Fin M) (ZMod 2) → MvPolynomial (Fin Ntot) (ZMod 2)) :=
    MvPolynomial.rename_injective ι ι.injective
  have heval_ne : φG P.det ≠ 0 := by
    rw [heval_eq]
    intro h0
    have h1 : MvPolynomial.rename ι P.det = 0 :=
      IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
    exact hP_ne (hren_inj (h1.trans (map_zero _).symm))
  rw [← map_det_eq] at heval_ne
  have hmapG' : P.map φG = cG • M_fn (GenField Ntot (ZMod 2)) wG := hmapG
  rw [hmapG', Matrix.det_smul] at heval_ne
  exact right_ne_zero_of_mul heval_ne

end HankelBorderAndBridge

/-! ### Section 3: Boundary-Box Matrices, `GenField` Lift, & Shared Asymmetric Two-Target Limit -/

section AsymmetricTwoTargetLimit

/-- Boundary-augmented `B^{(3)}` box matrix on `U` of size `(d + 1) × (d + 1)`:
`B_bdy(a, b) = ∑_{x, y ∈ U} L_{xy} λ_x λ_y (w_x + w_y)^3 w_x^a w_y^b`
`            + (if b = d then ∑_{x ∈ U} bdy x * λ_x * w_x^a else 0)`
`            + (if a = d then ∑_{x ∈ U} bdy x * λ_x * w_x^b else 0)`. -/
noncomputable def bdyBoxMat {U K : Type*} [Fintype U] [DecidableEq U] [Field K]
    (L : Tournament U) (w : U → K) (bdy : U → ZMod 2) (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun a b =>
    (∑ x : U, ∑ y : U, tourEntry (K := K) (L.adj x y) * lagWt w x * lagWt w y *
      (w x + w y) ^ 3 * w x ^ a.1 * w y ^ b.1) +
    (if b.1 = d then ∑ x : U, tourEntry (K := K) (bdy x) * lagWt w x * w x ^ a.1 else 0) +
    (if a.1 = d then ∑ x : U, tourEntry (K := K) (bdy x) * lagWt w x * w x ^ b.1 else 0)

/-- General shifted border matrix of size `(d + 1) × m`:
`H_gen(r, c) = ∑_{x ∈ U} E_col c x * λ_x * w_x^(r + sh_col c)`. -/
noncomputable def genBorderColMat {U K : Type*} [Fintype U] [DecidableEq U] [Field K]
    (w : U → K) (d m : ℕ) (E_col : Fin m → U → ZMod 2) (sh_col : Fin m → ℕ) :
    Matrix (Fin (d + 1)) (Fin m) K :=
  Matrix.of fun r c =>
    ∑ x : U, tourEntry (K := K) (E_col c x) * lagWt w x * w x ^ (r.1 + sh_col c)

/-- Bordered alternating matrix `Q = [[B_bdy, H_gen], [H_genᵀ, 0]]` of size `((d + 1) + m) × ((d + 1) + m)`. -/
noncomputable def codimBdyMat {U K : Type*} [Fintype U] [DecidableEq U] [Field K]
    (L : Tournament U) (w : U → K) (bdy : U → ZMod 2) (d m : ℕ)
    (E_col : Fin m → U → ZMod 2) (sh_col : Fin m → ℕ) :
    Matrix (Fin (d + 1) ⊕ Fin m) (Fin (d + 1) ⊕ Fin m) K :=
  Matrix.fromBlocks (bdyBoxMat L w bdy d) (genBorderColMat w d m E_col sh_col)
    (genBorderColMat w d m E_col sh_col)ᵀ 0

/-- Polynomial numerator of `codimBdyMat` on `Fin M` over `ZMod 2` after clearing `(Δ_all)^2`. -/
noncomputable def codimBdyPolyMat {M : ℕ} (L : Tournament (Fin M)) (bdy : Fin M → ZMod 2)
    (d m : ℕ) (E_col : Fin m → Fin M → ZMod 2) (sh_col : Fin m → ℕ) :
    Matrix (Fin (d + 1) ⊕ Fin m) (Fin (d + 1) ⊕ Fin m) (MvPolynomial (Fin M) (ZMod 2)) :=
  let Δ := deltaAllPoly M (ZMod 2)
  let Δc := deltaComplPoly M (ZMod 2)
  let Bpoly : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin M) (ZMod 2)) :=
    Matrix.of fun a b =>
      (∑ x : Fin M, ∑ y : Fin M,
        MvPolynomial.C (L.adj x y) * Δc x * Δc y *
          (MvPolynomial.X x + MvPolynomial.X y) ^ 3 *
          MvPolynomial.X x ^ a.1 * MvPolynomial.X y ^ b.1) +
      (if b.1 = d then ∑ x : Fin M, MvPolynomial.C (bdy x) * Δ * Δc x * MvPolynomial.X x ^ a.1 else 0) +
      (if a.1 = d then ∑ x : Fin M, MvPolynomial.C (bdy x) * Δ * Δc x * MvPolynomial.X x ^ b.1 else 0)
  let Hpoly : Matrix (Fin (d + 1)) (Fin m) (MvPolynomial (Fin M) (ZMod 2)) :=
    Matrix.of fun r c =>
      ∑ x : Fin M, MvPolynomial.C (E_col c x) * Δ * Δc x * MvPolynomial.X x ^ (r.1 + sh_col c)
  Matrix.fromBlocks Bpoly Hpoly Hpolyᵀ 0

/-- Transporting `codimBdyMat` along a vertex equivalence `e : U ≃ Fin M` preserves entries. -/
lemma codimBdyMat_reindex {U W K : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Field K] (e : U ≃ W) (L : Tournament U) (w : W → K) (bdy : U → ZMod 2) (d m : ℕ)
    (E_col : Fin m → U → ZMod 2) (sh_col : Fin m → ℕ) :
    codimBdyMat L (w ∘ e) bdy d m E_col sh_col =
      codimBdyMat
        ⟨fun x y => L.adj (e.symm x) (e.symm y),
         fun x => L.irrefl (e.symm x),
         fun x y h => L.complete (e.symm x) (e.symm y) (fun h' => h (e.symm.injective h'))⟩
        w (bdy ∘ e.symm) d m (fun c x => E_col c (e.symm x)) sh_col := by
  have hlag : ∀ x : U, lagWt (w ∘ e) x = lagWt w (e x) := lagWt_reindex e w
  have hB : bdyBoxMat L (w ∘ e) bdy d =
      bdyBoxMat
        ⟨fun x y => L.adj (e.symm x) (e.symm y),
         fun x => L.irrefl (e.symm x),
         fun x y h => L.complete (e.symm x) (e.symm y) (fun h' => h (e.symm.injective h'))⟩
        w (bdy ∘ e.symm) d := by
    ext a b
    simp only [bdyBoxMat, Matrix.of_apply]
    congr 1
    · congr 1
      · rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun y _ => by simp [hlag]
      · split_ifs
        · rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun x _ => by simp [hlag]
        · rfl
    · split_ifs
      · rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun x _ => by simp [hlag]
      · rfl
  have hH : genBorderColMat (w ∘ e) d m E_col sh_col =
      genBorderColMat w d m (fun c x => E_col c (e.symm x)) sh_col := by
    ext r c
    simp only [genBorderColMat, Matrix.of_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => by simp [hlag]
  unfold codimBdyMat
  rw [hB, hH]

/-- **Generic-Field Embedding for `codimBdyMat`:**
If there exists ANY char-2 field `K₀` and injective `w₀ : U → K₀` with
`(codimBdyMat L w₀ bdy d m E_col sh_col).det ≠ 0`, then for ANY `ι : U ↪ Fin Ntot`,
`(codimBdyMat L (genNodes Ntot (ZMod 2) ∘ ι) bdy d m E_col sh_col).det ≠ 0`! -/
theorem codimBdyMat_embed_genField {U : Type} [Fintype U] [DecidableEq U] {Ntot d m : ℕ}
    (L : Tournament U) (bdy : U → ZMod 2) (E_col : Fin m → U → ZMod 2) (sh_col : Fin m → ℕ)
    (hwit : ∃ (K₀ : Type) (_ : Field K₀) (_ : CharP K₀ 2) (w₀ : U → K₀),
      Function.Injective w₀ ∧ (codimBdyMat L w₀ bdy d m E_col sh_col).det ≠ 0)
    (ι : U ↪ Fin Ntot) :
    letI : CharP (GenField Ntot (ZMod 2)) 2 := charP_genField_zmod2 Ntot
    (codimBdyMat L (genNodes Ntot (ZMod 2) ∘ ι) bdy d m E_col sh_col).det ≠ 0 := by
  let _ : CharP (GenField Ntot (ZMod 2)) 2 := charP_genField_zmod2 Ntot
  let M := Fintype.card U
  let e : U ≃ Fin M := Fintype.equivFin U
  let L' : Tournament (Fin M) :=
    ⟨fun x y => L.adj (e.symm x) (e.symm y),
     fun x => L.irrefl (e.symm x),
     fun x y h => L.complete (e.symm x) (e.symm y) (fun h' => h (e.symm.injective h'))⟩
  let bdy' : Fin M → ZMod 2 := bdy ∘ e.symm
  let E' : Fin m → Fin M → ZMod 2 := fun c x => E_col c (e.symm x)
  let ι' : Fin M ↪ Fin Ntot := ⟨fun x => ι (e.symm x), fun x y h => e.symm.injective (ι.injective h)⟩
  have heqG : codimBdyMat L (genNodes Ntot (ZMod 2) ∘ ι) bdy d m E_col sh_col =
      codimBdyMat L' (genNodes Ntot (ZMod 2) ∘ ι') bdy' d m E' sh_col := by
    have hcomp : genNodes Ntot (ZMod 2) ∘ ι = (genNodes Ntot (ZMod 2) ∘ ι') ∘ e := by
      funext u; change genNodes Ntot (ZMod 2) (ι u) = genNodes Ntot (ZMod 2) (ι (e.symm (e u))); simp
    rw [hcomp]; exact codimBdyMat_reindex e L _ bdy d m E_col sh_col
  rw [heqG]
  refine genField_det_ne_zero_of_char2_witness (codimBdyPolyMat L' bdy' d m E' sh_col)
    (fun K _ _ w => codimBdyMat L' w bdy' d m E' sh_col) ?_ ?_ ι'
  · intro K _ _ w hw
    have hf : ∀ z : ZMod 2, ZMod.castHom (dvd_refl 2) K z = tourEntry (K := K) z := fun z => by
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 z with rfl | rfl <;> simp [tourEntry]
    let Δv : K := MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) K) w (deltaAllPoly M (ZMod 2))
    have hΔ_ne : Δv ≠ 0 := eval₂_deltaAllPoly_ne_zero (ZMod.castHom (dvd_refl 2) K) hw
    refine ⟨Δv ^ 2, pow_ne_zero 2 hΔ_ne, ?_⟩
    ext i j
    have hΔc : ∀ x : Fin M,
        MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) K) w (deltaComplPoly M (ZMod 2) x) = Δv * lagWt w x :=
      fun x => by rw [lagWt_eq_lagrangeWeight]; exact eval₂_deltaCompl_eq (ZMod.castHom (dvd_refl 2) K) hw x
    cases i with
    | inl a =>
      cases j with
      | inl b =>
        simp only [codimBdyPolyMat, codimBdyMat, Matrix.map_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.smul_apply, smul_eq_mul, bdyBoxMat, Matrix.of_apply,
          MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, hf, hΔc]
        have h1 : (∑ x : Fin M, ∑ y : Fin M,
            tourEntry (K := K) (L'.adj x y) * (Δv * lagWt w x) * (Δv * lagWt w y) *
              (w x + w y) ^ 3 * w x ^ a.1 * w y ^ b.1) =
            Δv ^ 2 * ∑ x : Fin M, ∑ y : Fin M,
              tourEntry (K := K) (L'.adj x y) * lagWt w x * lagWt w y *
                (w x + w y) ^ 3 * w x ^ a.1 * w y ^ b.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        have h2 : MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) K) w (if b.1 = d then
              ∑ x : Fin M, MvPolynomial.C (bdy' x) * deltaAllPoly M (ZMod 2) *
                deltaComplPoly M (ZMod 2) x * MvPolynomial.X x ^ a.1 else 0) =
            Δv ^ 2 * (if b.1 = d then ∑ x : Fin M, tourEntry (K := K) (bdy' x) * lagWt w x * w x ^ a.1 else 0) := by
          split_ifs
          · simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
              MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hf, hΔc]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          · simp
        have h3 : MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) K) w (if a.1 = d then
              ∑ x : Fin M, MvPolynomial.C (bdy' x) * deltaAllPoly M (ZMod 2) *
                deltaComplPoly M (ZMod 2) x * MvPolynomial.X x ^ b.1 else 0) =
            Δv ^ 2 * (if a.1 = d then ∑ x : Fin M, tourEntry (K := K) (bdy' x) * lagWt w x * w x ^ b.1 else 0) := by
          split_ifs
          · simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
              MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hf, hΔc]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          · simp
        rw [h1, h2, h3]; ring
      | inr c =>
        simp only [codimBdyPolyMat, codimBdyMat, Matrix.map_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.smul_apply, smul_eq_mul, genBorderColMat, Matrix.of_apply,
          MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hf, hΔc]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    | inr c =>
      cases j with
      | inl r =>
        simp only [codimBdyPolyMat, codimBdyMat, Matrix.map_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, genBorderColMat, Matrix.of_apply,
          MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hf, hΔc]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      | inr c' =>
        simp [codimBdyPolyMat, codimBdyMat]
  · rcases hwit with ⟨K₀, _, _, w₀, hw₀, hdet₀⟩
    refine ⟨K₀, inferInstance, inferInstance, w₀ ∘ e.symm, hw₀.comp e.symm.injective, ?_⟩
    have hcomp : w₀ = (w₀ ∘ e.symm) ∘ e := by funext u; simp
    rw [hcomp, codimBdyMat_reindex e L (w₀ ∘ e.symm) bdy d m E_col sh_col] at hdet₀
    exact hdet₀

set_option maxHeartbeats 800000 in
/-- **Shared Asymmetric Two-Target Split-Box `τ = t⁻² → ∞` Limit (`two_target_split_box_limit_asym`):**
Works for ALL `s ≥ 0` and ALL `s2 : ℕ`!
On `V` with `r₁ ≠ r₂` and `R := {v : V // v ≠ r₁ ∧ v ≠ r₂}` of cardinality `2s + 5`,
given `s + 1` borders anchored at `r₁` and `s2` borders anchored at `r₂`,
if `(HmatSq w0 2 E₁).det ≠ 0` AND `(codimBdyMat L_R w0 (fun q => L.adj q.1 r₂) (2 * s + 1) (s2 * 2) E₂_flat sh₂_flat).det ≠ 0`,
then `∃ w : V → RatFunc K, Function.Injective w ∧ (genBorderedMat L w (2 * s + 1) 2 ((s + 1) + s2) anchor ind delta).det ≠ 0`! -/
theorem two_target_split_box_limit_asym {V K : Type} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    (L : Tournament V) (s s2 : ℕ)
    (r₁ r₂ : V) (hr₁₂ : r₁ ≠ r₂)
    (hcardR : Fintype.card {v : V // v ≠ r₁ ∧ v ≠ r₂} = 2 * s + 5)
    (ind : Fin ((s + 1) + s2) → V → ZMod 2)
    (hind₁ : ∀ c : Fin (s + 1), ind (Fin.castAdd s2 c) r₁ = 0)
    (hind₂ : ∀ c : Fin s2, ind (Fin.natAdd (s + 1) c) r₂ = 0)
    (delta : Fin ((s + 1) + s2) → Fin ((s + 1) + s2) → ZMod 2)
    (w0 : {v : V // v ≠ r₁ ∧ v ≠ r₂} → K) (hw0 : Function.Injective w0)
    (α₁ α₂ : K) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hα₁₂ : α₁ ≠ α₂)
    (hH₁ : (HmatSq w0 2 (fun c q => ind (Fin.castAdd s2 c) q.1)).det ≠ 0)
    (hQ : (codimBdyMat (inducedTournament L (fun v => v ≠ r₁ ∧ v ≠ r₂)) w0
      (fun q => L.adj q.1 r₂) (2 * s + 1) (s2 * 2)
      (fun k q => ind (Fin.natAdd (s + 1) (finProdFinEquiv.symm k).1) q.1)
      (fun k => (finProdFinEquiv.symm k).2.1)).det ≠ 0) :
    let anchor : Fin ((s + 1) + s2) → V := Fin.addCases (fun _ => r₁) (fun _ => r₂)
    ∃ w : V → RatFunc K, Function.Injective w ∧
      (genBorderedMat L w (2 * s + 1) 2 ((s + 1) + s2) anchor ind delta).det ≠ 0 := by
  let R := {v : V // v ≠ r₁ ∧ v ≠ r₂}
  let L_R := inducedTournament L (fun v => v ≠ r₁ ∧ v ≠ r₂)
  let anchor : Fin ((s + 1) + s2) → V := Fin.addCases (fun _ => r₁) (fun _ => r₂)
  let t : RatFunc K := RatFunc.X
  have ht_ne : t ≠ 0 := RatFunc.X_ne_zero
  have hC0_add : ∀ a b : K, C0 (a + b) = C0 a + C0 b := fun a b => Subtype.ext (by simp [C0_val, map_add])
  have hC0_mul : ∀ a b : K, C0 (a * b) = C0 a * C0 b := fun a b => Subtype.ext (by simp [C0_val, map_mul])
  have hC0_pow : ∀ (a : K) (n : ℕ), C0 (a ^ n) = C0 a ^ n := fun a n => Subtype.ext (by simp [C0_val, map_pow])
  have hα₁₂_add : α₁ + α₂ ≠ 0 := by rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr hα₁₂
  -- Specialize `w r₁ = α₁ t⁻²`, `w r₂ = α₂ t⁻²`, `w q = w0 q`:
  let w : V → RatFunc K := fun v =>
    if h1 : v = r₁ then (C0 α₁ : RatFunc K) * (t ^ 2)⁻¹
    else if h2 : v = r₂ then (C0 α₂ : RatFunc K) * (t ^ 2)⁻¹
    else (C0 (w0 ⟨v, h1, h2⟩) : RatFunc K)
  have hw_r₁ : w r₁ = (C0 α₁ : RatFunc K) * (t ^ 2)⁻¹ := by simp [w]
  have hw_r₂ : w r₂ = (C0 α₂ : RatFunc K) * (t ^ 2)⁻¹ := by simp [w, hr₁₂.symm]
  have hw_R : ∀ q : R, w q.1 = (C0 (w0 q) : RatFunc K) := fun q => by simp [w, q.2.1, q.2.2]
  have hw_inj : Function.Injective w := by
    intro x y hxy
    have hnot_eq_pole : ∀ (α c : K), α ≠ 0 → (C0 α : RatFunc K) * (t ^ 2)⁻¹ ≠ C0 c := fun α c hα h => by
      have hmul : (C0 c * eps0 ^ 2 : Reg0 K) = C0 α := by
        apply Subtype.ext
        change (C0 c : RatFunc K) * t ^ 2 = C0 α
        rw [← h, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 ht_ne), mul_one]
      have hev := congrArg eval0 hmul
      simp only [map_mul, map_pow, eval0_C0, eval0_eps0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hev
      exact hα hev.symm
    by_cases hx1 : x = r₁ <;> by_cases hy1 : y = r₁
    · rw [hx1, hy1]
    · by_cases hy2 : y = r₂
      · rw [hx1, hy2, hw_r₁, hw_r₂] at hxy
        have hC : (C0 α₁ : RatFunc K) = C0 α₂ := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 ht_ne)) hxy
        have hev := congrArg eval0 (Subtype.ext hC : (C0 α₁ : Reg0 K) = C0 α₂)
        simp only [eval0_C0] at hev; exact absurd hev hα₁₂
      · rw [hx1, hw_r₁, hw_R ⟨y, hy1, hy2⟩] at hxy
        exact absurd hxy (hnot_eq_pole α₁ (w0 ⟨y, hy1, hy2⟩) hα₁)
    · by_cases hx2 : x = r₂
      · rw [hx2, hy1, hw_r₁, hw_r₂] at hxy
        have hC : (C0 α₂ : RatFunc K) = C0 α₁ := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 ht_ne)) hxy
        have hev := congrArg eval0 (Subtype.ext hC : (C0 α₂ : Reg0 K) = C0 α₁)
        simp only [eval0_C0] at hev; exact absurd hev.symm hα₁₂
      · rw [hy1, hw_r₁, hw_R ⟨x, hx1, hx2⟩] at hxy
        exact absurd hxy.symm (hnot_eq_pole α₁ (w0 ⟨x, hx1, hx2⟩) hα₁)
    · by_cases hx2 : x = r₂ <;> by_cases hy2 : y = r₂
      · rw [hx2, hy2]
      · rw [hx2, hw_r₂, hw_R ⟨y, hy1, hy2⟩] at hxy
        exact absurd hxy (hnot_eq_pole α₂ (w0 ⟨y, hy1, hy2⟩) hα₂)
      · rw [hy2, hw_r₂, hw_R ⟨x, hx1, hx2⟩] at hxy
        exact absurd hxy.symm (hnot_eq_pole α₂ (w0 ⟨x, hx1, hx2⟩) hα₂)
      · rw [hw_R ⟨x, hx1, hx2⟩, hw_R ⟨y, hy1, hy2⟩] at hxy
        have hev := congrArg eval0 (Subtype.ext hxy : (C0 (w0 ⟨x, hx1, hx2⟩) : Reg0 K) = C0 (w0 ⟨y, hy1, hy2⟩))
        simp only [eval0_C0] at hev; exact congrArg Subtype.val (hw0 hev)
  refine ⟨w, hw_inj, ?_⟩
  -- Key `Reg0 K` factorizations for `w q + w rᵢ`, `w r₁ + w r₂`, and `lagWt w v`:
  let f₁ : R → Reg0 K := fun q => C0 α₁ + eps0 ^ 2 * C0 (w0 q)
  let f₂ : R → Reg0 K := fun q => C0 α₂ + eps0 ^ 2 * C0 (w0 q)
  have hf₁_ev : ∀ q : R, eval0 (f₁ q) = α₁ := fun q => by simp [f₁]
  have hf₂_ev : ∀ q : R, eval0 (f₂ q) = α₂ := fun q => by simp [f₂]
  have hf₁_ne : ∀ q : R, eval0 (f₁ q) ≠ 0 := fun q => by rw [hf₁_ev]; exact hα₁
  have hf₂_ne : ∀ q : R, eval0 (f₂ q) ≠ 0 := fun q => by rw [hf₂_ev]; exact hα₂
  have hwr_diff : w r₁ + w r₂ = (C0 (α₁ + α₂) : RatFunc K) * (t ^ 2)⁻¹ := by
    rw [hw_r₁, hw_r₂, ← add_mul, ← Subring.coe_add, hC0_add]
  have hq_r₁ : ∀ q : R, w q.1 + w r₁ = (f₁ q : RatFunc K) * (t ^ 2)⁻¹ := fun q => by
    rw [hw_R q, hw_r₁]
    simp only [f₁, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val]
    have hmul : (t : RatFunc K) ^ 2 * (t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 ht_ne)
    change (C0 (w0 q) : RatFunc K) + C0 α₁ * (t ^ 2)⁻¹ = (C0 α₁ + t ^ 2 * C0 (w0 q)) * (t ^ 2)⁻¹
    calc
      (C0 (w0 q) : RatFunc K) + C0 α₁ * (t ^ 2)⁻¹
        = C0 α₁ * (t ^ 2)⁻¹ + (t ^ 2 * (t ^ 2)⁻¹) * C0 (w0 q) := by rw [hmul]; ring
      _ = _ := by ring
  have hq_r₂ : ∀ q : R, w q.1 + w r₂ = (f₂ q : RatFunc K) * (t ^ 2)⁻¹ := fun q => by
    rw [hw_R q, hw_r₂]
    simp only [f₂, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val]
    have hmul : (t : RatFunc K) ^ 2 * (t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 ht_ne)
    change (C0 (w0 q) : RatFunc K) + C0 α₂ * (t ^ 2)⁻¹ = (C0 α₂ + t ^ 2 * C0 (w0 q)) * (t ^ 2)⁻¹
    calc
      (C0 (w0 q) : RatFunc K) + C0 α₂ * (t ^ 2)⁻¹
        = C0 α₂ * (t ^ 2)⁻¹ + (t ^ 2 * (t ^ 2)⁻¹) * C0 (w0 q) := by rw [hmul]; ring
      _ = _ := by ring
  -- Splitting `∑ v : V` into `r₁`, `r₂`, and `∑ q : R`:
  have hsum_V : ∀ (F : V → RatFunc K),
      (∑ v : V, F v) = F r₁ + F r₂ + ∑ q : R, F q.1 := by
    intro F
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)]
    have hr₂_mem : r₂ ∈ (Finset.univ : Finset V).erase r₁ := Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_univ r₂⟩
    rw [← Finset.add_sum_erase _ _ hr₂_mem, ← add_assoc]
    congr 1
    symm
    refine Finset.sum_bij (fun q _ => q.1)
      (fun q _ => Finset.mem_erase.mpr ⟨q.2.2, Finset.mem_erase.mpr ⟨q.2.1, Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  -- `lagWt w q = t^4 * lagRegR q` for `q ∈ R`:
  let lagRegR : R → Reg0 K := fun q => C0 (lagWt w0 q) * invReg0 (f₁ q) (hf₁_ne q) * invReg0 (f₂ q) (hf₂_ne q)
  have hlag_R : ∀ q : R, lagWt w q.1 = t ^ 4 * (lagRegR q : RatFunc K) := fun q => by
    unfold lagWt
    have hr₁_mem : r₁ ∈ (Finset.univ : Finset V).erase q.1 := Finset.mem_erase.mpr ⟨q.2.1.symm, Finset.mem_univ r₁⟩
    rw [← Finset.mul_prod_erase _ _ hr₁_mem]
    have hr₂_mem : r₂ ∈ ((Finset.univ : Finset V).erase q.1).erase r₁ :=
      Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_erase.mpr ⟨q.2.2.symm, Finset.mem_univ r₂⟩⟩
    rw [← Finset.mul_prod_erase _ _ hr₂_mem]
    have hrest : (∏ v ∈ (((Finset.univ : Finset V).erase q.1).erase r₁).erase r₂, (w q.1 - w v)) =
        (C0 (∏ v ∈ (Finset.univ : Finset R).erase q, (w0 q - w0 v)) : RatFunc K) := by
      rw [C0_val, map_prod]
      refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1⟩)
        (fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun v hv => ⟨v.1, Finset.mem_erase.mpr ⟨v.2.2, Finset.mem_erase.mpr ⟨v.2.1,
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h), Finset.mem_univ _⟩⟩⟩, rfl⟩)
        (fun v hv => by
          have hv2 : v ≠ r₂ := (Finset.mem_erase.mp hv).1
          have hv1 : v ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          rw [hw_R q, hw_R ⟨v, hv1, hv2⟩, C0_val, C0_val, ← map_sub])
    rw [hrest, char2_sub_eq_add (w q.1) (w r₁), char2_sub_eq_add (w q.1) (w r₂), hq_r₁ q, hq_r₂ q]
    simp only [lagRegR, lagWt, Subring.coe_mul, invReg0_val, C0_val, map_inv₀]
    rw [mul_inv, mul_inv, mul_inv, mul_inv, inv_inv]
    ring
  -- `lagWt w r₁ = t^(4s + 12) * lagRegPole₁` and `lagWt w r₂ = t^(4s + 12) * lagRegPole₂`:
  let lagRegPole₁ : Reg0 K :=
    invReg0 (C0 (α₁ + α₂)) (by simp [hα₁₂_add]) * ∏ q : R, invReg0 (f₁ q) (hf₁_ne q)
  let lagRegPole₂ : Reg0 K :=
    invReg0 (C0 (α₁ + α₂)) (by simp [hα₁₂_add]) * ∏ q : R, invReg0 (f₂ q) (hf₂_ne q)
  have hlag_r₁ : lagWt w r₁ = t ^ (4 * s + 12) * (lagRegPole₁ : RatFunc K) := by
    unfold lagWt
    have hr₂_mem : r₂ ∈ (Finset.univ : Finset V).erase r₁ := Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_univ r₂⟩
    rw [← Finset.mul_prod_erase _ _ hr₂_mem]
    have hrest : (∏ v ∈ ((Finset.univ : Finset V).erase r₁).erase r₂, (w r₁ - w v)) =
        ∏ q : R, ((f₁ q : RatFunc K) * (t ^ 2)⁻¹) := by
      symm
      refine Finset.prod_bij (fun q _ => q.1)
        (fun q _ => Finset.mem_erase.mpr ⟨q.2.2, Finset.mem_erase.mpr ⟨q.2.1, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
        (fun q _ => by rw [char2_sub_eq_add, add_comm, hq_r₁ q])
    rw [hrest, char2_sub_eq_add, hwr_diff, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, hcardR, inv_pow, ← pow_mul]
    simp only [lagRegPole₁, Subring.coe_mul, SubmonoidClass.coe_finsetProd, invReg0_val]
    rw [mul_inv, mul_inv, mul_inv, inv_inv, inv_inv, Finset.prod_inv_distrib]
    have hexp : t ^ 2 * t ^ (2 * (2 * s + 5)) = t ^ (4 * s + 12) := by
      rw [← pow_add]; congr 1; omega
    calc
      ((C0 (α₁ + α₂) : RatFunc K)⁻¹ * t ^ 2) * ((∏ x : R, (f₁ x : RatFunc K))⁻¹ * t ^ (2 * (2 * s + 5)))
        = (t ^ 2 * t ^ (2 * (2 * s + 5))) * ((C0 (α₁ + α₂) : RatFunc K)⁻¹ * (∏ x : R, (f₁ x : RatFunc K))⁻¹) := by ring
      _ = _ := by rw [hexp]
  have hlag_r₂ : lagWt w r₂ = t ^ (4 * s + 12) * (lagRegPole₂ : RatFunc K) := by
    unfold lagWt
    have hr₁_mem : r₁ ∈ (Finset.univ : Finset V).erase r₂ := Finset.mem_erase.mpr ⟨hr₁₂, Finset.mem_univ r₁⟩
    rw [← Finset.mul_prod_erase _ _ hr₁_mem]
    have hrest : (∏ v ∈ ((Finset.univ : Finset V).erase r₂).erase r₁, (w r₂ - w v)) =
        ∏ q : R, ((f₂ q : RatFunc K) * (t ^ 2)⁻¹) := by
      symm
      refine Finset.prod_bij (fun q _ => q.1)
        (fun q _ => Finset.mem_erase.mpr ⟨q.2.1, Finset.mem_erase.mpr ⟨q.2.2, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1⟩, Finset.mem_univ _, rfl⟩)
        (fun q _ => by rw [char2_sub_eq_add, add_comm, hq_r₂ q])
    rw [hrest, char2_sub_eq_add, add_comm (w r₂) (w r₁), hwr_diff, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hcardR, inv_pow, ← pow_mul]
    simp only [lagRegPole₂, Subring.coe_mul, SubmonoidClass.coe_finsetProd, invReg0_val]
    rw [mul_inv, mul_inv, mul_inv, inv_inv, inv_inv, Finset.prod_inv_distrib]
    have hexp : t ^ 2 * t ^ (2 * (2 * s + 5)) = t ^ (4 * s + 12) := by
      rw [← pow_add]; congr 1; omega
    calc
      ((C0 (α₁ + α₂) : RatFunc K)⁻¹ * t ^ 2) * ((∏ x : R, (f₂ x : RatFunc K))⁻¹ * t ^ (2 * (2 * s + 5)))
        = (t ^ 2 * t ^ (2 * (2 * s + 5))) * ((C0 (α₁ + α₂) : RatFunc K)⁻¹ * (∏ x : R, (f₂ x : RatFunc K))⁻¹) := by ring
      _ = _ := by rw [hexp]
  have hlagPole₂_ev : eval0 lagRegPole₂ = (α₁ + α₂)⁻¹ * (α₂ ^ (2 * s + 5))⁻¹ := by
    simp only [lagRegPole₂, map_mul, eval0_invReg0, eval0_C0, map_prod, hf₂_ev, Finset.prod_const,
      Finset.card_univ, inv_pow]
    rw [hcardR]
  -- Define split-box + asymmetric scaling matrix `U`:
  -- `U₁ (i, 0) ↦ t⁻¹ (Y + w r₂) X^i`, `U₂ (i, 1) ↦ t⁻² (Y + w r₁) X^i`, `L₁ ↦ t⁵`, `L₂ ↦ t⁶`!
  let M := genBorderedMat L w (2 * s + 1) 2 ((s + 1) + s2) anchor ind delta
  let Idx := (Fin (2 * s + 1 + 1) × Fin 2) ⊕ (Fin ((s + 1) + s2) × Fin 2)
  let boxSc : Fin 2 → RatFunc K := fun b => if b = 0 then t⁻¹ else (t ^ 2)⁻¹
  let wrOther : Fin 2 → V := fun b => if b = 0 then r₂ else r₁
  let bdrSc : Fin ((s + 1) + s2) → RatFunc K := Fin.addCases (fun _ => t ^ 5) (fun _ => t ^ 6)
  let U_box : Matrix (Fin (2 * s + 1 + 1) × Fin 2) (Fin (2 * s + 1 + 1) × Fin 2) (RatFunc K) :=
    Matrix.of fun ib₁ ib₂ =>
      if ib₁.1 = ib₂.1 then
        if ib₂.2 = 1 then boxSc ib₁.2
        else boxSc ib₁.2 * w (wrOther ib₁.2)
      else 0
  let U_bdr : Matrix (Fin ((s + 1) + s2) × Fin 2) (Fin ((s + 1) + s2) × Fin 2) (RatFunc K) :=
    Matrix.diagonal fun cm => bdrSc cm.1
  let U : Matrix Idx Idx (RatFunc K) := Matrix.fromBlocks U_box 0 0 U_bdr
  -- Explicit formula for every block of `U * M * Uᵀ`:
  have hUMUT : ∀ x y : Idx, (U * M * Uᵀ) x y =
      match x, y with
      | Sum.inl ib₁, Sum.inl ib₂ =>
          boxSc ib₁.2 * boxSc ib₂.2 *
            ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
              (w p + w q) ^ 3 * w p ^ ib₁.1.1 * w q ^ ib₂.1.1 *
              (w q + w (wrOther ib₁.2)) * (w p + w (wrOther ib₂.2))
      | Sum.inl ib, Sum.inr cm =>
          boxSc ib.2 * bdrSc cm.1 *
            ∑ q : V, tourEntry (K := RatFunc K) (ind cm.1 q) * lagWt w q *
              (w q + w (anchor cm.1)) ^ 3 * w q ^ (ib.1.1 + cm.2.1) *
              (w (anchor cm.1) + w (wrOther ib.2))
      | Sum.inr cm, Sum.inl ib =>
          boxSc ib.2 * bdrSc cm.1 *
            ∑ q : V, tourEntry (K := RatFunc K) (ind cm.1 q) * lagWt w q *
              (w q + w (anchor cm.1)) ^ 3 * w q ^ (ib.1.1 + cm.2.1) *
              (w (anchor cm.1) + w (wrOther ib.2))
      | Sum.inr cm₁, Sum.inr cm₂ =>
          bdrSc cm₁.1 * bdrSc cm₂.1 *
            tourEntry (K := RatFunc K) (delta cm₁.1 cm₂.1) *
              (w (anchor cm₁.1) + w (anchor cm₂.1)) ^ 3 *
              w (anchor cm₂.1) ^ cm₁.2.1 * w (anchor cm₁.1) ^ cm₂.2.1 := by
    have hblk : U * M * Uᵀ = Matrix.fromBlocks
        (U_box * boxBlock L w (2 * s + 1) 2 * U_boxᵀ)
        (U_box * borderBlock w (2 * s + 1) 2 ((s + 1) + s2) anchor ind * U_bdrᵀ)
        (U_bdr * (borderBlock w (2 * s + 1) 2 ((s + 1) + s2) anchor ind)ᵀ * U_boxᵀ)
        (U_bdr * cornerBlock w 2 ((s + 1) + s2) anchor delta * U_bdrᵀ) := by
      change Matrix.fromBlocks U_box 0 0 U_bdr *
          Matrix.fromBlocks (boxBlock L w (2 * s + 1) 2)
            (borderBlock w (2 * s + 1) 2 ((s + 1) + s2) anchor ind)
            (borderBlock w (2 * s + 1) 2 ((s + 1) + s2) anchor ind)ᵀ
            (cornerBlock w 2 ((s + 1) + s2) anchor delta) *
          (Matrix.fromBlocks U_box 0 0 U_bdr)ᵀ = _
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    have hU_box_mul : ∀ {β : Type} (X : Matrix (Fin (2 * s + 1 + 1) × Fin 2) β (RatFunc K))
        (i : Fin (2 * s + 1 + 1)) (b : Fin 2) (y : β),
        (U_box * X) (i, b) y = boxSc b * (X (i, 1) y + w (wrOther b) * X (i, 0) y) := fun X i b y => by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp only [Fin.sum_univ_two, U_box, Matrix.of_apply, ↓reduceIte]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [if_neg h01]; ring
      · intro i' _ hi'; refine Finset.sum_eq_zero fun b' _ => by simp [U_box, hi'.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hmul_U_boxT : ∀ {α : Type} (X : Matrix α (Fin (2 * s + 1 + 1) × Fin 2) (RatFunc K))
        (x : α) (i : Fin (2 * s + 1 + 1)) (b : Fin 2),
        (X * U_boxᵀ) x (i, b) = boxSc b * (X x (i, 1) + w (wrOther b) * X x (i, 0)) := fun X x i b => by
      have htr : (X * U_boxᵀ) x (i, b) = (U_box * Xᵀ) (i, b) x := by
        have := congrArg (fun Y => Y x (i, b)) (Matrix.transpose_mul U_box Xᵀ)
        simpa [Matrix.transpose_transpose] using this.symm
      rw [htr, hU_box_mul]; rfl
    have hU_bdrT : U_bdrᵀ = U_bdr := Matrix.diagonal_transpose _
    intro x y
    rw [hblk]
    cases x with
    | inl ib₁ =>
      cases y with
      | inl ib₂ =>
        rw [Matrix.fromBlocks_apply₁₁, Matrix.mul_assoc, hU_box_mul, hmul_U_boxT, hmul_U_boxT]
        simp only [boxBlock, Matrix.of_apply, Fin.val_one, Fin.val_zero, add_zero, zero_add]
        have hsum_comb :
            ((∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ (ib₁.1.1 + 1) * w q ^ (1 + ib₂.1.1)) +
              w (wrOther ib₂.2) * ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ ib₁.1.1 * w q ^ (1 + ib₂.1.1)) +
            w (wrOther ib₁.2) *
              ((∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                  (w p + w q) ^ 3 * w p ^ (ib₁.1.1 + 1) * w q ^ ib₂.1.1) +
                w (wrOther ib₂.2) * ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                  (w p + w q) ^ 3 * w p ^ ib₁.1.1 * w q ^ ib₂.1.1) =
            ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
              (w p + w q) ^ 3 * w p ^ ib₁.1.1 * w q ^ ib₂.1.1 *
              (w q + w (wrOther ib₁.2)) * (w p + w (wrOther ib₂.2)) := by
          simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [pow_succ, add_comm 1 ib₂.1.1, pow_succ]; ring
        calc
          boxSc ib₁.2 * (boxSc ib₂.2 * ((∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ (ib₁.1.1 + 1) * w q ^ (1 + ib₂.1.1)) +
              w (wrOther ib₂.2) * ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ ib₁.1.1 * w q ^ (1 + ib₂.1.1)) +
            w (wrOther ib₁.2) * (boxSc ib₂.2 * ((∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ (ib₁.1.1 + 1) * w q ^ ib₂.1.1) +
              w (wrOther ib₂.2) * ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ ib₁.1.1 * w q ^ ib₂.1.1)))
            = boxSc ib₁.2 * boxSc ib₂.2 * (((∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                  (w p + w q) ^ 3 * w p ^ (ib₁.1.1 + 1) * w q ^ (1 + ib₂.1.1)) +
                w (wrOther ib₂.2) * ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                  (w p + w q) ^ 3 * w p ^ ib₁.1.1 * w q ^ (1 + ib₂.1.1)) +
              w (wrOther ib₁.2) * ((∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                  (w p + w q) ^ 3 * w p ^ (ib₁.1.1 + 1) * w q ^ ib₂.1.1) +
                w (wrOther ib₂.2) * ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                  (w p + w q) ^ 3 * w p ^ ib₁.1.1 * w q ^ ib₂.1.1)) := by ring
          _ = _ := by rw [hsum_comb]
      | inr cm =>
        rw [Matrix.fromBlocks_apply₁₂, hU_bdrT, Matrix.mul_diagonal, hU_box_mul]
        simp only [borderBlock, Matrix.of_apply, Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        have hcomb : (∑ q : V, (tourEntry (K := RatFunc K) (ind cm.1 q) * lagWt w q *
              (w q + w (anchor cm.1)) ^ 3 * w q ^ (ib₁.1.1 + cm.2.1) * w (anchor cm.1) +
            w (wrOther ib₁.2) * (tourEntry (K := RatFunc K) (ind cm.1 q) * lagWt w q *
              (w q + w (anchor cm.1)) ^ 3 * w q ^ (ib₁.1.1 + cm.2.1)))) =
            ∑ q : V, tourEntry (K := RatFunc K) (ind cm.1 q) * lagWt w q *
              (w q + w (anchor cm.1)) ^ 3 * w q ^ (ib₁.1.1 + cm.2.1) *
              (w (anchor cm.1) + w (wrOther ib₁.2)) :=
          Finset.sum_congr rfl fun q _ => by ring
        rw [hcomb]; ring
    | inr cm =>
      cases y with
      | inl ib =>
        rw [Matrix.fromBlocks_apply₂₁, Matrix.mul_assoc, Matrix.diagonal_mul, hmul_U_boxT]
        simp only [Matrix.transpose_apply, borderBlock, Matrix.of_apply, Fin.val_one, Fin.val_zero,
          pow_one, pow_zero, mul_one]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        have hcomb : (∑ q : V, (tourEntry (K := RatFunc K) (ind cm.1 q) * lagWt w q *
              (w q + w (anchor cm.1)) ^ 3 * w q ^ (ib.1.1 + cm.2.1) * w (anchor cm.1) +
            w (wrOther ib.2) * (tourEntry (K := RatFunc K) (ind cm.1 q) * lagWt w q *
              (w q + w (anchor cm.1)) ^ 3 * w q ^ (ib.1.1 + cm.2.1)))) =
            ∑ q : V, tourEntry (K := RatFunc K) (ind cm.1 q) * lagWt w q *
              (w q + w (anchor cm.1)) ^ 3 * w q ^ (ib.1.1 + cm.2.1) *
              (w (anchor cm.1) + w (wrOther ib.2)) :=
          Finset.sum_congr rfl fun q _ => by ring
        rw [hcomb]; ring
      | inr cm₂ =>
        rw [Matrix.fromBlocks_apply₂₂, hU_bdrT, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp only [cornerBlock, Matrix.of_apply]; ring
  -- Helpers for exact `Reg0 K` analysis of each block!
  have hteC : ∀ b : ZMod 2, (C0 (tourEntry (K := K) b) : RatFunc K) = tourEntry (K := RatFunc K) b :=
    fun b => by rw [C0_val, tourEntry_map]
  -- Helper: `t^a * (t^b)⁻¹ = t^(a - b)` when `b ≤ a`:
  have ht_sub : ∀ a b : ℕ, b ≤ a → t ^ a * (t ^ b)⁻¹ = t ^ (a - b) := fun a b hba => by
    have hsplit : t ^ a = t ^ (a - b) * t ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]
    rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero b ht_ne), mul_one]
  -- 1. Corner block `L × L`: every entry is `O(t) → 0`!
  have hcorner_reg : ∀ cm₁ cm₂ : Fin ((s + 1) + s2) × Fin 2,
      ∃ r : Reg0 K, eval0 r = 0 ∧ (r : RatFunc K) = (U * M * Uᵀ) (Sum.inr cm₁) (Sum.inr cm₂) := by
    intro cm₁ cm₂
    rw [hUMUT]; dsimp only
    by_cases hsame : anchor cm₁.1 = anchor cm₂.1
    · exact ⟨0, map_zero _, by rw [hsame, char2_add_self]; simp⟩
    · have hanc_sc : ∀ c : Fin ((s + 1) + s2),
          ∃ α : K, w (anchor c) = (C0 α : RatFunc K) * (t ^ 2)⁻¹ := fun c => by
        induction c using Fin.addCases with
        | left _ => exact ⟨α₁, by simp only [anchor, Fin.addCases_left]; exact hw_r₁⟩
        | right _ => exact ⟨α₂, by simp only [anchor, Fin.addCases_right]; exact hw_r₂⟩
      rcases hanc_sc cm₁.1 with ⟨a₁, hwa₁⟩
      rcases hanc_sc cm₂.1 with ⟨a₂, hwa₂⟩
      have hsc_prod : bdrSc cm₁.1 * bdrSc cm₂.1 = t ^ 11 := by
        revert hsame
        induction cm₁.1 using Fin.addCases with
        | left _ =>
          induction cm₂.1 using Fin.addCases with
          | left _ => intro h; exact absurd (by simp [anchor, Fin.addCases_left]) h
          | right _ => intro _; simp only [bdrSc, Fin.addCases_left, Fin.addCases_right]; ring
        | right _ =>
          induction cm₂.1 using Fin.addCases with
          | left _ => intro _; simp only [bdrSc, Fin.addCases_left, Fin.addCases_right]; ring
          | right _ => intro h; exact absurd (by simp [anchor, Fin.addCases_right]) h
      have hm12 : 2 * cm₁.2.1 + 2 * cm₂.2.1 + 1 ≤ 5 := by have := cm₁.2.2; have := cm₂.2.2; omega
      let exp := 5 - 2 * cm₁.2.1 - 2 * cm₂.2.1
      refine ⟨eps0 ^ exp *
          C0 (tourEntry (K := K) (delta cm₁.1 cm₂.1) * (a₁ + a₂) ^ 3 * a₂ ^ cm₁.2.1 * a₁ ^ cm₂.2.1),
        by rw [map_mul, map_pow, eval0_eps0, zero_pow (by omega), zero_mul], ?_⟩
      rw [hsc_prod, hwa₁, hwa₂]
      simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hC0_mul, hC0_pow, hC0_add,
        Subring.coe_add, hteC]
      rw [← add_mul, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have hpow : t ^ 11 * ((t ^ (2 * 3))⁻¹ * (t ^ (2 * cm₁.2.1))⁻¹ * (t ^ (2 * cm₂.2.1))⁻¹) = t ^ exp := by
        rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add, ht_sub _ _ (by omega)]
        congr 1; omega
      calc
        t ^ exp * (tourEntry (K := RatFunc K) (delta cm₁.1 cm₂.1) * ((C0 a₁ : RatFunc K) + C0 a₂) ^ 3 *
            (C0 a₂) ^ cm₁.2.1 * (C0 a₁) ^ cm₂.2.1)
          = (t ^ 11 * ((t ^ (2 * 3))⁻¹ * (t ^ (2 * cm₁.2.1))⁻¹ * (t ^ (2 * cm₂.2.1))⁻¹)) *
              (tourEntry (K := RatFunc K) (delta cm₁.1 cm₂.1) * ((C0 a₁ : RatFunc K) + C0 a₂) ^ 3 *
                (C0 a₂) ^ cm₁.2.1 * (C0 a₁) ^ cm₂.2.1) := by rw [hpow]
        _ = _ := by ring
  -- 2. Border block `box × L`: converges to `diag(c₁ H₁, c₂ H₂)`!
  let c₁ : K := α₁ ^ 2 * α₂⁻¹ * (α₁ + α₂)
  let c₂ : K := α₂ ^ 2 * α₁⁻¹ * (α₁ + α₂)
  have hc₁_ne : c₁ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα₁) (inv_ne_zero hα₂)) hα₁₂_add
  have hc₂_ne : c₂ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα₂) (inv_ne_zero hα₁)) hα₁₂_add
  let L_lim : Matrix (Fin (2 * s + 1 + 1) × Fin 2) (Fin ((s + 1) + s2) × Fin 2) K :=
    Matrix.of fun ib cm =>
      Fin.addCases
        (fun c => if ib.2 = 0 then c₁ * ∑ q : R, tourEntry (K := K) (ind (Fin.castAdd s2 c) q.1) *
            lagWt w0 q * w0 q ^ (ib.1.1 + cm.2.1) else 0)
        (fun c => if ib.2 = 1 then c₂ * ∑ q : R, tourEntry (K := K) (ind (Fin.natAdd (s + 1) c) q.1) *
            lagWt w0 q * w0 q ^ (ib.1.1 + cm.2.1) else 0)
        cm.1
  have hborder_reg : ∀ (ib : Fin (2 * s + 1 + 1) × Fin 2) (cm : Fin ((s + 1) + s2) × Fin 2),
      ∃ r : Reg0 K, eval0 r = L_lim ib cm ∧ (r : RatFunc K) = (U * M * Uᵀ) (Sum.inl ib) (Sum.inr cm) := by
    intro ⟨i, b⟩ ⟨c, m⟩
    rw [hUMUT]; dsimp only
    have him : 2 * (i.1 + m.1) + 4 ≤ 4 * s + 8 := by have := i.2; have := m.2; omega
    have hb01 : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    induction c using Fin.addCases with
    | left c₀ =>
      have hanc : anchor (Fin.castAdd s2 c₀) = r₁ := Fin.addCases_left c₀
      have hsc_bdr : bdrSc (Fin.castAdd s2 c₀) = t ^ 5 := Fin.addCases_left c₀
      rw [hanc, hsc_bdr]
      rcases hb01 with rfl | rfl
      · -- `b = 0`: `U₁ × L₁`, converges to `c₁ * H₁`!
        have hsc : boxSc 0 * t ^ 5 = t ^ 4 := by
          simp only [boxSc, ↓reduceIte]
          calc t⁻¹ * t ^ 5 = (t⁻¹ * t) * t ^ 4 := by ring
            _ = t ^ 4 := by rw [inv_mul_cancel₀ ht_ne, one_mul]
        have hwoth : wrOther 0 = r₂ := rfl
        rw [hsc, hwoth, hsum_V]
        have hr1_0 : tourEntry (K := RatFunc K) (ind (Fin.castAdd s2 c₀) r₁) * lagWt w r₁ *
            (w r₁ + w r₁) ^ 3 * w r₁ ^ (i.1 + m.1) * (w r₁ + w r₂) = 0 := by rw [char2_add_self]; simp
        let r2Reg : Reg0 K :=
          eps0 ^ (4 * s + 8 - 2 * (i.1 + m.1)) * C0 (tourEntry (K := K) (ind (Fin.castAdd s2 c₀) r₂)) *
            lagRegPole₂ * C0 (α₁ + α₂) ^ 4 * C0 α₂ ^ (i.1 + m.1)
        have hr2_val : (r2Reg : RatFunc K) =
            t ^ 4 * (tourEntry (K := RatFunc K) (ind (Fin.castAdd s2 c₀) r₂) * lagWt w r₂ *
              (w r₂ + w r₁) ^ 3 * w r₂ ^ (i.1 + m.1) * (w r₁ + w r₂)) := by
          simp only [r2Reg, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
          rw [hlag_r₂, add_comm (w r₂) (w r₁), hwr_diff, hw_r₂, mul_pow, mul_pow, inv_pow, inv_pow,
            ← pow_mul, ← pow_mul]
          have hpow : t ^ 4 * t ^ (4 * s + 12) * ((t ^ (2 * 3))⁻¹ * (t ^ (2 * (i.1 + m.1)))⁻¹ * (t ^ 2)⁻¹) =
              t ^ (4 * s + 8 - 2 * (i.1 + m.1)) := by
            rw [← pow_add, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add, ht_sub _ _ (by omega)]
            congr 1; omega
          calc
            t ^ (4 * s + 8 - 2 * (i.1 + m.1)) * tourEntry (K := RatFunc K) (ind (Fin.castAdd s2 c₀) r₂) *
                (lagRegPole₂ : RatFunc K) * (C0 (α₁ + α₂)) ^ 4 * (C0 α₂) ^ (i.1 + m.1)
              = (t ^ 4 * t ^ (4 * s + 12) * ((t ^ (2 * 3))⁻¹ * (t ^ (2 * (i.1 + m.1)))⁻¹ * (t ^ 2)⁻¹)) *
                  (tourEntry (K := RatFunc K) (ind (Fin.castAdd s2 c₀) r₂) * (lagRegPole₂ : RatFunc K) *
                    (C0 (α₁ + α₂)) ^ 4 * (C0 α₂) ^ (i.1 + m.1)) := by rw [hpow]; ring
            _ = _ := by ring
        let qReg : R → Reg0 K := fun q =>
          C0 (tourEntry (K := K) (ind (Fin.castAdd s2 c₀) q.1) * lagWt w0 q * w0 q ^ (i.1 + m.1) * (α₁ + α₂)) *
            invReg0 (f₂ q) (hf₂_ne q) * f₁ q ^ 2
        have hq_val : ∀ q : R, (qReg q : RatFunc K) =
            t ^ 4 * (tourEntry (K := RatFunc K) (ind (Fin.castAdd s2 c₀) q.1) * lagWt w q.1 *
              (w q.1 + w r₁) ^ 3 * w q.1 ^ (i.1 + m.1) * (w r₁ + w r₂)) := fun q => by
          rw [hlag_R q, hq_r₁ q, hw_R q, hwr_diff]
          simp only [qReg, lagRegR, hC0_mul, hC0_pow, Subring.coe_mul, SubmonoidClass.coe_pow, invReg0_val, hteC]
          have hcan1 : (f₁ q : RatFunc K)⁻¹ * (f₁ q : RatFunc K) = 1 :=
            inv_mul_cancel₀ (fun h => hf₁_ne q (by have : f₁ q = 0 := Subtype.ext h; rw [this, map_zero]))
          have hcan2 : t ^ 4 * t ^ 4 * ((t ^ 2)⁻¹) ^ 3 * (t ^ 2)⁻¹ = 1 := by
            rw [inv_pow, ← pow_mul, ← pow_add, mul_assoc (t ^ (4 + 4)), ← mul_inv, ← pow_add]
            exact mul_inv_cancel₀ (pow_ne_zero 8 ht_ne)
          rw [mul_pow]
          calc
            tourEntry (K := RatFunc K) (ind (Fin.castAdd s2 c₀) q.1) * (C0 (lagWt w0 q) : RatFunc K) *
                (C0 (w0 q)) ^ (i.1 + m.1) * C0 (α₁ + α₂) * (f₂ q : RatFunc K)⁻¹ * (f₁ q) ^ 2
              = tourEntry (K := RatFunc K) (ind (Fin.castAdd s2 c₀) q.1) * (C0 (lagWt w0 q) : RatFunc K) *
                  (C0 (w0 q)) ^ (i.1 + m.1) * C0 (α₁ + α₂) * (f₂ q : RatFunc K)⁻¹ * (f₁ q) ^ 2 *
                  ((f₁ q : RatFunc K)⁻¹ * f₁ q) * (t ^ 4 * t ^ 4 * ((t ^ 2)⁻¹) ^ 3 * (t ^ 2)⁻¹) := by
                rw [hcan1, hcan2, mul_one, mul_one]
            _ = _ := by ring
        refine ⟨r2Reg + ∑ q : R, qReg q, ?_, ?_⟩
        · simp only [map_add, map_sum, r2Reg, map_mul, map_pow, eval0_eps0,
            zero_pow (by omega : 4 * s + 8 - 2 * (i.1 + m.1) ≠ 0), zero_mul, zero_add,
            qReg, eval0_C0, eval0_invReg0, hf₁_ev, hf₂_ev, L_lim, Matrix.of_apply,
            Fin.addCases_left, ↓reduceIte, c₁, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, hr1_0, zero_add, mul_add, hr2_val, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun q _ => hq_val q
      · -- `b = 1`: `U₂ × L₁ = 0` identically!
        refine ⟨0, ?_, ?_⟩
        · simp [L_lim, Fin.addCases_left]
        · have hwoth : wrOther 1 = r₁ := rfl
          rw [hwoth]; simp only [char2_add_self, mul_zero, Finset.sum_const_zero, ZeroMemClass.coe_zero]
    | right c₀ =>
      have hanc : anchor (Fin.natAdd (s + 1) c₀) = r₂ := Fin.addCases_right c₀
      have hsc_bdr : bdrSc (Fin.natAdd (s + 1) c₀) = t ^ 6 := Fin.addCases_right c₀
      rw [hanc, hsc_bdr]
      rcases hb01 with rfl | rfl
      · -- `b = 0`: `U₁ × L₂ = 0` identically!
        refine ⟨0, ?_, ?_⟩
        · simp [L_lim, Fin.addCases_right]
        · have hwoth : wrOther 0 = r₂ := rfl
          rw [hwoth]; simp only [char2_add_self, mul_zero, Finset.sum_const_zero, ZeroMemClass.coe_zero]
      · -- `b = 1`: `U₂ × L₂`, converges to `c₂ * H₂`!
        have hsc : boxSc 1 * t ^ 6 = t ^ 4 := by
          simp only [boxSc, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; rw [mul_comm]; exact ht_sub 6 2 (by omega)
        have hwoth : wrOther 1 = r₁ := rfl
        rw [hsc, hwoth, hsum_V]
        have hr2_0 : tourEntry (K := RatFunc K) (ind (Fin.natAdd (s + 1) c₀) r₂) * lagWt w r₂ *
            (w r₂ + w r₂) ^ 3 * w r₂ ^ (i.1 + m.1) * (w r₂ + w r₁) = 0 := by rw [char2_add_self]; simp
        let r1Reg : Reg0 K :=
          eps0 ^ (4 * s + 8 - 2 * (i.1 + m.1)) * C0 (tourEntry (K := K) (ind (Fin.natAdd (s + 1) c₀) r₁)) *
            lagRegPole₁ * C0 (α₁ + α₂) ^ 4 * C0 α₁ ^ (i.1 + m.1)
        have hr1_val : (r1Reg : RatFunc K) =
            t ^ 4 * (tourEntry (K := RatFunc K) (ind (Fin.natAdd (s + 1) c₀) r₁) * lagWt w r₁ *
              (w r₁ + w r₂) ^ 3 * w r₁ ^ (i.1 + m.1) * (w r₂ + w r₁)) := by
          simp only [r1Reg, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
          rw [hlag_r₁, add_comm (w r₂) (w r₁), hwr_diff, hw_r₁, mul_pow, mul_pow, inv_pow, inv_pow,
            ← pow_mul, ← pow_mul]
          have hpow : t ^ 4 * t ^ (4 * s + 12) * ((t ^ (2 * 3))⁻¹ * (t ^ (2 * (i.1 + m.1)))⁻¹ * (t ^ 2)⁻¹) =
              t ^ (4 * s + 8 - 2 * (i.1 + m.1)) := by
            rw [← pow_add, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add, ht_sub _ _ (by omega)]
            congr 1; omega
          calc
            t ^ (4 * s + 8 - 2 * (i.1 + m.1)) * tourEntry (K := RatFunc K) (ind (Fin.natAdd (s + 1) c₀) r₁) *
                (lagRegPole₁ : RatFunc K) * (C0 (α₁ + α₂)) ^ 4 * (C0 α₁) ^ (i.1 + m.1)
              = (t ^ 4 * t ^ (4 * s + 12) * ((t ^ (2 * 3))⁻¹ * (t ^ (2 * (i.1 + m.1)))⁻¹ * (t ^ 2)⁻¹)) *
                  (tourEntry (K := RatFunc K) (ind (Fin.natAdd (s + 1) c₀) r₁) * (lagRegPole₁ : RatFunc K) *
                    (C0 (α₁ + α₂)) ^ 4 * (C0 α₁) ^ (i.1 + m.1)) := by rw [hpow]; ring
            _ = _ := by ring
        let qReg : R → Reg0 K := fun q =>
          C0 (tourEntry (K := K) (ind (Fin.natAdd (s + 1) c₀) q.1) * lagWt w0 q * w0 q ^ (i.1 + m.1) * (α₁ + α₂)) *
            invReg0 (f₁ q) (hf₁_ne q) * f₂ q ^ 2
        have hq_val : ∀ q : R, (qReg q : RatFunc K) =
            t ^ 4 * (tourEntry (K := RatFunc K) (ind (Fin.natAdd (s + 1) c₀) q.1) * lagWt w q.1 *
              (w q.1 + w r₂) ^ 3 * w q.1 ^ (i.1 + m.1) * (w r₂ + w r₁)) := fun q => by
          rw [hlag_R q, hq_r₂ q, hw_R q, add_comm (w r₂) (w r₁), hwr_diff]
          simp only [qReg, lagRegR, hC0_mul, hC0_pow, Subring.coe_mul, SubmonoidClass.coe_pow, invReg0_val, hteC]
          have hcan1 : (f₂ q : RatFunc K)⁻¹ * (f₂ q : RatFunc K) = 1 :=
            inv_mul_cancel₀ (fun h => hf₂_ne q (by have : f₂ q = 0 := Subtype.ext h; rw [this, map_zero]))
          have hcan2 : t ^ 4 * t ^ 4 * ((t ^ 2)⁻¹) ^ 3 * (t ^ 2)⁻¹ = 1 := by
            rw [inv_pow, ← pow_mul, ← pow_add, mul_assoc (t ^ (4 + 4)), ← mul_inv, ← pow_add]
            exact mul_inv_cancel₀ (pow_ne_zero 8 ht_ne)
          rw [mul_pow]
          calc
            tourEntry (K := RatFunc K) (ind (Fin.natAdd (s + 1) c₀) q.1) * (C0 (lagWt w0 q) : RatFunc K) *
                (C0 (w0 q)) ^ (i.1 + m.1) * C0 (α₁ + α₂) * (f₁ q : RatFunc K)⁻¹ * (f₂ q) ^ 2
              = tourEntry (K := RatFunc K) (ind (Fin.natAdd (s + 1) c₀) q.1) * (C0 (lagWt w0 q) : RatFunc K) *
                  (C0 (w0 q)) ^ (i.1 + m.1) * C0 (α₁ + α₂) * (f₁ q : RatFunc K)⁻¹ * (f₂ q) ^ 2 *
                  ((f₂ q : RatFunc K)⁻¹ * f₂ q) * (t ^ 4 * t ^ 4 * ((t ^ 2)⁻¹) ^ 3 * (t ^ 2)⁻¹) := by
                rw [hcan1, hcan2, mul_one, mul_one]
            _ = _ := by ring
        refine ⟨r1Reg + ∑ q : R, qReg q, ?_, ?_⟩
        · simp only [map_add, map_sum, r1Reg, map_mul, map_pow, eval0_eps0,
            zero_pow (by omega : 4 * s + 8 - 2 * (i.1 + m.1) ≠ 0), zero_mul, zero_add,
            qReg, eval0_C0, eval0_invReg0, hf₁_ev, hf₂_ev, L_lim, Matrix.of_apply,
            Fin.addCases_right, ↓reduceIte, c₂, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, hr2_0, add_zero, mul_add, hr1_val, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun q _ => hq_val q
  -- 3. Box block `box × box`: `U₁ × U₁ → 0`, `U₁ × U₂ → 0`, `U₂ × U₁ → 0`, `U₂ × U₂ → α₂⁻² B_lim`!
  let B_lim_box : Matrix (Fin (2 * s + 1 + 1) × Fin 2) (Fin (2 * s + 1 + 1) × Fin 2) K :=
    Matrix.of fun ib₁ ib₂ =>
      if ib₁.2 = 1 ∧ ib₂.2 = 1 then
        (α₂ ^ 2)⁻¹ * bdyBoxMat L_R w0 (fun q => L.adj q.1 r₂) (2 * s + 1) ib₁.1 ib₂.1
      else 0
  have hbox_reg : ∀ (ib₁ ib₂ : Fin (2 * s + 1 + 1) × Fin 2),
      ∃ r : Reg0 K, eval0 r = B_lim_box ib₁ ib₂ ∧ (r : RatFunc K) = (U * M * Uᵀ) (Sum.inl ib₁) (Sum.inl ib₂) := by
    intro ⟨a, b₁⟩ ⟨b, b₂⟩
    rw [hUMUT]; dsimp only
    -- Helper: `w x + w rᵢ` in `Reg0 * t⁻²`:
    have hdiff_r₁ : ∀ x : V, ∃ g : Reg0 K, w x + w r₁ = (g : RatFunc K) * (t ^ 2)⁻¹ := fun x => by
      by_cases hx1 : x = r₁
      · exact ⟨0, by rw [hx1, char2_add_self]; simp⟩
      · by_cases hx2 : x = r₂
        · exact ⟨C0 (α₁ + α₂), by rw [hx2, add_comm, hwr_diff]⟩
        · exact ⟨f₁ ⟨x, hx1, hx2⟩, hq_r₁ ⟨x, hx1, hx2⟩⟩
    have hdiff_r₂ : ∀ x : V, ∃ g : Reg0 K, w x + w r₂ = (g : RatFunc K) * (t ^ 2)⁻¹ := fun x => by
      by_cases hx2 : x = r₂
      · exact ⟨0, by rw [hx2, char2_add_self]; simp⟩
      · by_cases hx1 : x = r₁
        · exact ⟨C0 (α₁ + α₂), by rw [hx1, hwr_diff]⟩
        · exact ⟨f₂ ⟨x, hx1, hx2⟩, hq_r₂ ⟨x, hx1, hx2⟩⟩
    have hdiff_pq : ∀ p q : V, ∃ g : Reg0 K, w p + w q = (g : RatFunc K) * (t ^ 2)⁻¹ := fun p q => by
      by_cases hp1 : p = r₁
      · subst hp1; rcases hdiff_r₁ q with ⟨g, hg⟩; exact ⟨g, by rw [add_comm, hg]⟩
      · by_cases hp2 : p = r₂
        · subst hp2; rcases hdiff_r₂ q with ⟨g, hg⟩; exact ⟨g, by rw [add_comm, hg]⟩
        · by_cases hq1 : q = r₁
          · subst hq1; exact hdiff_r₁ p
          · by_cases hq2 : q = r₂
            · subst hq2; exact hdiff_r₂ p
            · refine ⟨eps0 ^ 2 * C0 (w0 ⟨p, hp1, hp2⟩ + w0 ⟨q, hq1, hq2⟩), ?_⟩
              rw [hw_R ⟨p, hp1, hp2⟩, hw_R ⟨q, hq1, hq2⟩]
              simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hC0_add, Subring.coe_add]
              change (C0 (w0 ⟨p, hp1, hp2⟩) : RatFunc K) + C0 (w0 ⟨q, hq1, hq2⟩) =
                t ^ 2 * ((C0 (w0 ⟨p, hp1, hp2⟩) : RatFunc K) + C0 (w0 ⟨q, hq1, hq2⟩)) * (t ^ 2)⁻¹
              calc
                (C0 (w0 ⟨p, hp1, hp2⟩) : RatFunc K) + C0 (w0 ⟨q, hq1, hq2⟩)
                  = (t ^ 2 * (t ^ 2)⁻¹) * ((C0 (w0 ⟨p, hp1, hp2⟩) : RatFunc K) + C0 (w0 ⟨q, hq1, hq2⟩)) := by
                    rw [mul_inv_cancel₀ (pow_ne_zero 2 ht_ne), one_mul]
                _ = _ := by ring
    have hlag_pow_pole : ∀ (v : V), (v = r₁ ∨ v = r₂) → ∀ i : Fin (2 * s + 1 + 1),
        ∃ g : Reg0 K, lagWt w v * w v ^ i.1 = t ^ (4 * s + 12 - 2 * i.1) * (g : RatFunc K) := by
      intro v hv i
      have hi : 2 * i.1 ≤ 4 * s + 12 := by have := i.2; omega
      rcases hv with rfl | rfl
      · refine ⟨lagRegPole₁ * C0 α₁ ^ i.1, ?_⟩
        rw [hlag_r₁, hw_r₁, mul_pow, inv_pow, ← pow_mul]
        simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
        calc
          t ^ (4 * s + 12) * (lagRegPole₁ : RatFunc K) * ((C0 α₁ : RatFunc K) ^ i.1 * (t ^ (2 * i.1))⁻¹)
            = (t ^ (4 * s + 12) * (t ^ (2 * i.1))⁻¹) * ((lagRegPole₁ : RatFunc K) * (C0 α₁) ^ i.1) := by ring
          _ = _ := by rw [ht_sub _ _ hi]
      · refine ⟨lagRegPole₂ * C0 α₂ ^ i.1, ?_⟩
        rw [hlag_r₂, hw_r₂, mul_pow, inv_pow, ← pow_mul]
        simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
        calc
          t ^ (4 * s + 12) * (lagRegPole₂ : RatFunc K) * ((C0 α₂ : RatFunc K) ^ i.1 * (t ^ (2 * i.1))⁻¹)
            = (t ^ (4 * s + 12) * (t ^ (2 * i.1))⁻¹) * ((lagRegPole₂ : RatFunc K) * (C0 α₂) ^ i.1) := by ring
          _ = _ := by rw [ht_sub _ _ hi]
    -- Case split on `(b₁, b₂)`!
    by_cases h11 : b₁ = 1 ∧ b₂ = 1
    · -- `U₂ × U₂`: `boxSc 1 * boxSc 1 = t⁻⁴`, `wrOther 1 = r₁`!
      rcases h11 with ⟨rfl, rfl⟩
      have hsc : boxSc (1 : Fin 2) * boxSc (1 : Fin 2) = (t ^ 4)⁻¹ := by
        simp only [boxSc, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [← mul_inv]; congr 1; ring
      have hwoth : wrOther (1 : Fin 2) = r₁ := rfl
      rw [hsc, hwoth]
      -- Split outer `p` and inner `q` via `hsum_V`, dropping `p = r₁`, `q = r₁`, and `(r₂, r₂)`!
      let T : V → V → RatFunc K := fun p q =>
        tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
          (w p + w q) ^ 3 * w p ^ a.1 * w q ^ b.1 * (w q + w r₁) * (w p + w r₁)
      have hTp1 : ∀ q : V, T r₁ q = 0 := fun q => by simp [T, char2_add_self]
      have hTq1 : ∀ p : V, T p r₁ = 0 := fun p => by simp [T, char2_add_self]
      have hT22 : T r₂ r₂ = 0 := by simp [T, L.irrefl, tourEntry_zero]
      have hsum_split : (∑ p : V, ∑ q : V, T p q) =
          (∑ p : R, ∑ q : R, T p.1 q.1) + (∑ p : R, T p.1 r₂) + (∑ q : R, T r₂ q.1) := by
        rw [hsum_V (fun p => ∑ q : V, T p q)]
        simp_rw [hTp1, Finset.sum_const_zero, zero_add, hsum_V (fun q => T r₂ q), hTq1, hT22, zero_add]
        have hR : (∑ p : R, ∑ q : V, T p.1 q) = (∑ p : R, T p.1 r₂) + ∑ p : R, ∑ q : R, T p.1 q.1 := by
          simp_rw [hsum_V (fun q => T _ q), hTq1, zero_add, Finset.sum_add_distrib]
        rw [hR]; ring
      -- Part A: `(p, q) ∈ R × R` gives `t⁴ * (α₂⁻² * B^{(3)}_R + O(t²))`!
      let regRR : R → R → Reg0 K := fun p q =>
        C0 (tourEntry (K := K) (L.adj p.1 q.1) * lagWt w0 p * lagWt w0 q *
          (w0 p + w0 q) ^ 3 * w0 p ^ a.1 * w0 q ^ b.1) *
        invReg0 (f₂ p) (hf₂_ne p) * invReg0 (f₂ q) (hf₂_ne q)
      have hregRR_val : ∀ p q : R, (regRR p q : RatFunc K) = (t ^ 4)⁻¹ * T p.1 q.1 := fun p q => by
        dsimp only [T]
        rw [hlag_R p, hlag_R q, hq_r₁ p, hq_r₁ q, hw_R p, hw_R q]
        simp only [regRR, lagRegR, hC0_mul, hC0_pow, hC0_add, Subring.coe_mul, Subring.coe_add,
          SubmonoidClass.coe_pow, invReg0_val, hteC]
        have hcp : (f₁ p : RatFunc K)⁻¹ * f₁ p = 1 :=
          inv_mul_cancel₀ (fun h => hf₁_ne p (by have : f₁ p = 0 := Subtype.ext h; rw [this, map_zero]))
        have hcq : (f₁ q : RatFunc K)⁻¹ * f₁ q = 1 :=
          inv_mul_cancel₀ (fun h => hf₁_ne q (by have : f₁ q = 0 := Subtype.ext h; rw [this, map_zero]))
        have hct : (t ^ 4)⁻¹ * t ^ 4 * t ^ 4 * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = 1 := by
          rw [inv_mul_cancel₀ (pow_ne_zero 4 ht_ne), one_mul, mul_assoc, ← mul_inv]
          have : t ^ 2 * t ^ 2 = t ^ 4 := by ring
          rw [this, mul_inv_cancel₀ (pow_ne_zero 4 ht_ne)]
        calc
          _ = (tourEntry (K := RatFunc K) (L.adj p.1 q.1) * (C0 (lagWt w0 p) : RatFunc K) *
                (C0 (lagWt w0 q)) * ((C0 (w0 p) : RatFunc K) + C0 (w0 q)) ^ 3 *
                (C0 (w0 p)) ^ a.1 * (C0 (w0 q)) ^ b.1 * (f₂ p : RatFunc K)⁻¹ * (f₂ q : RatFunc K)⁻¹) *
                ((f₁ p : RatFunc K)⁻¹ * f₁ p) * ((f₁ q : RatFunc K)⁻¹ * f₁ q) *
                ((t ^ 4)⁻¹ * t ^ 4 * t ^ 4 * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) := by
              rw [hcp, hcq, hct, mul_one, mul_one, mul_one]
          _ = _ := by ring
      -- Part B: `(p, r₂)` gives `t^(4s + 2 - 2b) * regPr₂ p`, nonzero at `t = 0` iff `b = 2s + 1`!
      let expB := 4 * s + 2 - 2 * b.1
      let regPr₂ : R → Reg0 K := fun p =>
        eps0 ^ expB * C0 (tourEntry (K := K) (L.adj p.1 r₂) * lagWt w0 p * w0 p ^ a.1 * α₂ ^ b.1 * (α₁ + α₂)) *
          lagRegPole₂ * f₂ p ^ 2
      have hregPr₂_val : ∀ p : R, (regPr₂ p : RatFunc K) = (t ^ 4)⁻¹ * T p.1 r₂ := fun p => by
        dsimp only [T]
        rw [hlag_R p, hlag_r₂, hq_r₂ p, add_comm (w r₂) (w r₁), hwr_diff, hq_r₁ p, hw_R p, hw_r₂]
        simp only [regPr₂, lagRegR, hC0_mul, hC0_pow, Subring.coe_mul, SubmonoidClass.coe_pow,
          eps0_val, invReg0_val, hteC]
        have hcp1 : (f₁ p : RatFunc K)⁻¹ * f₁ p = 1 :=
          inv_mul_cancel₀ (fun h => hf₁_ne p (by have : f₁ p = 0 := Subtype.ext h; rw [this, map_zero]))
        have hcp2 : (f₂ p : RatFunc K)⁻¹ * f₂ p = 1 :=
          inv_mul_cancel₀ (fun h => hf₂_ne p (by have : f₂ p = 0 := Subtype.ext h; rw [this, map_zero]))
        have hb_le : 2 * b.1 ≤ 4 * s + 2 := by have := b.2; omega
        have hct : (t ^ 4)⁻¹ * t ^ 4 * t ^ (4 * s + 12) * ((t ^ 2)⁻¹) ^ 3 * (t ^ 2)⁻¹ ^ b.1 *
            (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = t ^ expB := by
          rw [inv_mul_cancel₀ (pow_ne_zero 4 ht_ne), one_mul, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
          have hinv : ((t ^ (2 * 3))⁻¹ * (t ^ (2 * b.1))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) =
              (t ^ (2 * b.1 + 10))⁻¹ := by
            rw [← mul_inv, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add, ← pow_add]; congr 2; omega
          calc
            t ^ (4 * s + 12) * (t ^ (2 * 3))⁻¹ * (t ^ (2 * b.1))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹
              = t ^ (4 * s + 12) * ((t ^ (2 * 3))⁻¹ * (t ^ (2 * b.1))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) := by ring
            _ = t ^ (4 * s + 12) * (t ^ (2 * b.1 + 10))⁻¹ := by rw [hinv]
            _ = t ^ (4 * s + 12 - (2 * b.1 + 10)) := ht_sub _ _ (by omega)
            _ = t ^ expB := by congr 1; omega
        rw [mul_pow, mul_pow]
        calc
          _ = t ^ expB * (tourEntry (K := RatFunc K) (L.adj p.1 r₂) * (C0 (lagWt w0 p) : RatFunc K) *
                (C0 (w0 p)) ^ a.1 * (C0 α₂) ^ b.1 * C0 (α₁ + α₂) * (lagRegPole₂ : RatFunc K) *
                (f₂ p) ^ 2) * ((f₁ p : RatFunc K)⁻¹ * f₁ p) * ((f₂ p : RatFunc K)⁻¹ * f₂ p) := by
              rw [hcp1, hcp2, mul_one, mul_one]; ring
          _ = _ := by rw [← hct]; ring
      -- Part C: `(r₂, q)` gives `t^(4s + 2 - 2a) * regR₂q q`, nonzero at `t = 0` iff `a = 2s + 1`!
      let expA := 4 * s + 2 - 2 * a.1
      let regR₂q : R → Reg0 K := fun q =>
        eps0 ^ expA * C0 (tourEntry (K := K) (L.adj r₂ q.1) * lagWt w0 q * w0 q ^ b.1 * α₂ ^ a.1 * (α₁ + α₂)) *
          lagRegPole₂ * f₂ q ^ 2
      have hregR₂q_val : ∀ q : R, (regR₂q q : RatFunc K) = (t ^ 4)⁻¹ * T r₂ q.1 := fun q => by
        dsimp only [T]
        rw [hlag_R q, hlag_r₂, add_comm (w r₂) (w q.1), hq_r₂ q, add_comm (w r₂) (w r₁), hwr_diff, hq_r₁ q, hw_R q, hw_r₂]
        simp only [regR₂q, lagRegR, hC0_mul, hC0_pow, Subring.coe_mul, SubmonoidClass.coe_pow,
          eps0_val, invReg0_val, hteC]
        have hcq1 : (f₁ q : RatFunc K)⁻¹ * f₁ q = 1 :=
          inv_mul_cancel₀ (fun h => hf₁_ne q (by have : f₁ q = 0 := Subtype.ext h; rw [this, map_zero]))
        have hcq2 : (f₂ q : RatFunc K)⁻¹ * f₂ q = 1 :=
          inv_mul_cancel₀ (fun h => hf₂_ne q (by have : f₂ q = 0 := Subtype.ext h; rw [this, map_zero]))
        have ha_le : 2 * a.1 ≤ 4 * s + 2 := by have := a.2; omega
        have hct : (t ^ 4)⁻¹ * t ^ (4 * s + 12) * t ^ 4 * ((t ^ 2)⁻¹) ^ 3 * (t ^ 2)⁻¹ ^ a.1 *
            (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = t ^ expA := by
          have hinv : ((t ^ (2 * 3))⁻¹ * (t ^ (2 * a.1))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) =
              (t ^ (2 * a.1 + 10))⁻¹ := by
            rw [← mul_inv, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add, ← pow_add]; congr 2; omega
          rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul]
          calc
            (t ^ 4)⁻¹ * t ^ (4 * s + 12) * t ^ 4 * (t ^ (2 * 3))⁻¹ * (t ^ (2 * a.1))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹
              = ((t ^ 4)⁻¹ * t ^ 4) * (t ^ (4 * s + 12) * ((t ^ (2 * 3))⁻¹ * (t ^ (2 * a.1))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹)) := by ring
            _ = t ^ (4 * s + 12) * (t ^ (2 * a.1 + 10))⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero 4 ht_ne), one_mul, hinv]
            _ = t ^ (4 * s + 12 - (2 * a.1 + 10)) := ht_sub _ _ (by omega)
            _ = t ^ expA := by congr 1; omega
        rw [mul_pow, mul_pow]
        calc
          _ = t ^ expA * (tourEntry (K := RatFunc K) (L.adj r₂ q.1) * (C0 (lagWt w0 q) : RatFunc K) *
                (C0 (w0 q)) ^ b.1 * (C0 α₂) ^ a.1 * C0 (α₁ + α₂) * (lagRegPole₂ : RatFunc K) *
                (f₂ q) ^ 2) * ((f₁ q : RatFunc K)⁻¹ * f₁ q) * ((f₂ q : RatFunc K)⁻¹ * f₂ q) := by
              rw [hcq1, hcq2, mul_one, mul_one]; ring
          _ = _ := by rw [← hct]; ring
      -- Assemble `regTotal := ∑ p q, regRR p q + ∑ p, regPr₂ p + ∑ q, regR₂q q`!
      refine ⟨(∑ p : R, ∑ q : R, regRR p q) + (∑ p : R, regPr₂ p) + (∑ q : R, regR₂q q), ?_, ?_⟩
      · -- Evaluate at `t = 0`:
        have hev_RR : eval0 (∑ p : R, ∑ q : R, regRR p q) =
            (α₂ ^ 2)⁻¹ * ∑ p : R, ∑ q : R, tourEntry (K := K) (L_R.adj p q) *
              lagWt w0 p * lagWt w0 q * (w0 p + w0 q) ^ 3 * w0 p ^ a.1 * w0 q ^ b.1 := by
          simp only [map_sum, regRR, map_mul, eval0_C0, eval0_invReg0, hf₂_ev, L_R, inducedTournament]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [sq, mul_inv]; ring
        have hα2_pow : (α₂ ^ (2 * s + 5))⁻¹ * α₂ ^ (2 * s + 1) * α₂ ^ 2 = (α₂ ^ 2)⁻¹ := by
          have h1 : α₂ ^ (2 * s + 5) = α₂ ^ 2 * (α₂ ^ (2 * s + 1) * α₂ ^ 2) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [h1, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hα₂) (pow_ne_zero _ hα₂)), mul_one]
        have hev_B : eval0 (∑ p : R, regPr₂ p) =
            (α₂ ^ 2)⁻¹ * (if b.1 = 2 * s + 1 then ∑ p : R, tourEntry (K := K) (L.adj p.1 r₂) * lagWt w0 p * w0 p ^ a.1 else 0) := by
          by_cases hb : b.1 = 2 * s + 1
          · have hexp0 : expB = 0 := by omega
            simp only [map_sum, regPr₂, hexp0, pow_zero, one_mul, map_mul, map_pow, eval0_C0,
              hlagPole₂_ev, hf₂_ev, if_pos hb, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hcan : (α₁ + α₂) * (α₁ + α₂)⁻¹ = 1 := mul_inv_cancel₀ hα₁₂_add
            rw [hb]
            calc
              tourEntry (K := K) (L.adj p.1 r₂) * lagWt w0 p * w0 p ^ a.1 * α₂ ^ (2 * s + 1) * (α₁ + α₂) *
                  ((α₁ + α₂)⁻¹ * (α₂ ^ (2 * s + 5))⁻¹) * α₂ ^ 2
                = ((α₁ + α₂) * (α₁ + α₂)⁻¹) * ((α₂ ^ (2 * s + 5))⁻¹ * α₂ ^ (2 * s + 1) * α₂ ^ 2) *
                    (tourEntry (K := K) (L.adj p.1 r₂) * lagWt w0 p * w0 p ^ a.1) := by ring
              _ = _ := by rw [hcan, hα2_pow, one_mul]
          · have hexp_pos : expB ≠ 0 := by have := b.2; omega
            simp only [map_sum, regPr₂, map_mul, map_pow, eval0_eps0, zero_pow hexp_pos,
              zero_mul, Finset.sum_const_zero, if_neg hb, mul_zero]
        have hev_A : eval0 (∑ q : R, regR₂q q) =
            (α₂ ^ 2)⁻¹ * (if a.1 = 2 * s + 1 then ∑ q : R, tourEntry (K := K) (L.adj q.1 r₂) * lagWt w0 q * w0 q ^ b.1 else 0) := by
          by_cases ha : a.1 = 2 * s + 1
          · have hexp0 : expA = 0 := by omega
            simp only [map_sum, regR₂q, hexp0, pow_zero, one_mul, map_mul, map_pow, eval0_C0,
              hlagPole₂_ev, hf₂_ev, if_pos ha, Finset.mul_sum]
            -- Replace `L.adj r₂ q.1` by `L.adj q.1 r₂` using `∑_{q ∈ R} lagWt w0 q * w0 q^b = 0` (`b ≤ 2s + 1 < 2s + 4`)!
            have hflip : (∑ q : R, tourEntry (K := K) (L.adj r₂ q.1) * lagWt w0 q * w0 q ^ b.1) =
                ∑ q : R, tourEntry (K := K) (L.adj q.1 r₂) * lagWt w0 q * w0 q ^ b.1 := by
              have hcomp : ∀ q : R, tourEntry (K := K) (L.adj r₂ q.1) = tourEntry (K := K) (L.adj q.1 r₂) + 1 := fun q => by
                have hc := L.complete r₂ q.1 q.2.2.symm
                have h1 : L.adj r₂ q.1 = L.adj q.1 r₂ + 1 := by
                  generalize L.adj r₂ q.1 = x at hc ⊢; generalize L.adj q.1 r₂ = y at hc ⊢
                  revert x y hc; decide
                rw [h1, tourEntry_add, tourEntry_one]
              simp_rw [hcomp, add_mul, one_mul, Finset.sum_add_distrib]
              have hzero : (∑ q : R, lagWt w0 q * w0 q ^ b.1) = 0 :=
                lagWt_sum_pow_zero hw0 (by have := b.2; omega)
              rw [hzero, add_zero]
            have hcan : (α₁ + α₂) * (α₁ + α₂)⁻¹ = 1 := mul_inv_cancel₀ hα₁₂_add
            have hfac : (∑ q : R, tourEntry (K := K) (L.adj r₂ q.1) * lagWt w0 q * w0 q ^ b.1 * α₂ ^ a.1 * (α₁ + α₂) *
                ((α₁ + α₂)⁻¹ * (α₂ ^ (2 * s + 5))⁻¹) * α₂ ^ 2) =
                (α₂ ^ 2)⁻¹ * ∑ q : R, tourEntry (K := K) (L.adj r₂ q.1) * lagWt w0 q * w0 q ^ b.1 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [ha]
              calc
                tourEntry (K := K) (L.adj r₂ q.1) * lagWt w0 q * w0 q ^ b.1 * α₂ ^ (2 * s + 1) * (α₁ + α₂) *
                    ((α₁ + α₂)⁻¹ * (α₂ ^ (2 * s + 5))⁻¹) * α₂ ^ 2
                  = ((α₁ + α₂) * (α₁ + α₂)⁻¹) * ((α₂ ^ (2 * s + 5))⁻¹ * α₂ ^ (2 * s + 1) * α₂ ^ 2) *
                      (tourEntry (K := K) (L.adj r₂ q.1) * lagWt w0 q * w0 q ^ b.1) := by ring
                _ = _ := by rw [hcan, hα2_pow, one_mul]
            rw [hfac, hflip, Finset.mul_sum]
          · have hexp_pos : expA ≠ 0 := by have := a.2; omega
            simp only [map_sum, regR₂q, map_mul, map_pow, eval0_eps0, zero_pow hexp_pos,
              zero_mul, Finset.sum_const_zero, if_neg ha, mul_zero]
        simp only [map_add, hev_RR, hev_B, hev_A, B_lim_box, Matrix.of_apply, and_self, ↓reduceIte,
          bdyBoxMat]
        ring
      · simp only [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, hregRR_val, hregPr₂_val, hregR₂q_val]
        rw [hsum_split, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    · -- At least one of `b₁, b₂` is `0`: `boxSc b₁ * boxSc b₂ = (t^e)⁻¹` with `e ∈ {2, 3}`, EVERY term is `O(t) → 0`!
      have hsc_e : ∃ e : ℕ, e ≤ 3 ∧ boxSc b₁ * boxSc b₂ = (t ^ e)⁻¹ := by
        have hb₁ : b₁ = 0 ∨ b₁ = 1 := by fin_cases b₁ <;> simp
        have hb₂ : b₂ = 0 ∨ b₂ = 1 := by fin_cases b₂ <;> simp
        rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
        · exact ⟨2, by omega, by simp only [boxSc, ↓reduceIte]; rw [← mul_inv, sq]⟩
        · exact ⟨3, by omega, by simp only [boxSc, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; rw [← mul_inv]; congr 1; ring⟩
        · exact ⟨3, by omega, by simp only [boxSc, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; rw [← mul_inv]; congr 1⟩
        · exact absurd ⟨rfl, rfl⟩ h11
      rcases hsc_e with ⟨e, he_le, hsc_eq⟩
      rw [hsc_eq]
      -- Show every `(p, q)` term is `O(t) → 0`!
      have hterm : ∀ p q : V, ∃ r : Reg0 K, eval0 r = 0 ∧
          (r : RatFunc K) = (t ^ e)⁻¹ * (tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
            (w p + w q) ^ 3 * w p ^ a.1 * w q ^ b.1 * (w q + w (wrOther b₁)) * (w p + w (wrOther b₂))) := by
        intro p q
        have hgs1' : ∃ g : Reg0 K, w q + w (wrOther b₁) = (g : RatFunc K) * (t ^ 2)⁻¹ := by
          fin_cases b₁
          · exact hdiff_r₂ q
          · exact hdiff_r₁ q
        have hgs2' : ∃ g : Reg0 K, w p + w (wrOther b₂) = (g : RatFunc K) * (t ^ 2)⁻¹ := by
          fin_cases b₂
          · exact hdiff_r₂ p
          · exact hdiff_r₁ p
        rcases hgs1' with ⟨g1, hg1⟩
        rcases hgs2' with ⟨g2, hg2⟩
        by_cases hp : p = r₁ ∨ p = r₂
        · rcases hlag_pow_pole p hp a with ⟨gp, hgp⟩
          by_cases hq : q = r₁ ∨ q = r₂
          · rcases hlag_pow_pole q hq b with ⟨gq, hgq⟩
            rcases hdiff_pq p q with ⟨gd, hgd⟩
            let ex := (4 * s + 12 - 2 * a.1) + (4 * s + 12 - 2 * b.1) - (e + 10)
            have hex_pos : 1 ≤ ex := by have := a.2; have := b.2; omega
            refine ⟨eps0 ^ ex * C0 (tourEntry (K := K) (L.adj p q)) * gp * gq * gd ^ 3 * g1 * g2,
              by simp [zero_pow (by omega : ex ≠ 0)], ?_⟩
            have hrhs : (t ^ e)⁻¹ * (tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ a.1 * w q ^ b.1 * (w q + w (wrOther b₁)) * (w p + w (wrOther b₂))) =
                (t ^ e)⁻¹ * tourEntry (K := RatFunc K) (L.adj p q) * (lagWt w p * w p ^ a.1) *
                  (lagWt w q * w q ^ b.1) * (w p + w q) ^ 3 * (w q + w (wrOther b₁)) * (w p + w (wrOther b₂)) := by ring
            rw [hrhs, hgp, hgq, hgd, hg1, hg2, mul_pow, inv_pow, ← pow_mul]
            simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
            have hpow : (t ^ e)⁻¹ * t ^ (4 * s + 12 - 2 * a.1) * t ^ (4 * s + 12 - 2 * b.1) *
                (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = t ^ ex := by
              have hinv : (t ^ e)⁻¹ * (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = (t ^ (e + 10))⁻¹ := by
                rw [← mul_inv, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add, ← pow_add]
              calc
                (t ^ e)⁻¹ * t ^ (4 * s + 12 - 2 * a.1) * t ^ (4 * s + 12 - 2 * b.1) *
                    (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹
                  = t ^ ((4 * s + 12 - 2 * a.1) + (4 * s + 12 - 2 * b.1)) *
                      ((t ^ e)⁻¹ * (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) := by rw [pow_add]; ring
                _ = t ^ ((4 * s + 12 - 2 * a.1) + (4 * s + 12 - 2 * b.1)) * (t ^ (e + 10))⁻¹ := by rw [hinv]
                _ = t ^ ex := ht_sub _ _ (by have := a.2; have := b.2; omega)
            calc
              t ^ ex * tourEntry (K := RatFunc K) (L.adj p q) * (gp : RatFunc K) * gq * gd ^ 3 * g1 * g2
                = ((t ^ e)⁻¹ * t ^ (4 * s + 12 - 2 * a.1) * t ^ (4 * s + 12 - 2 * b.1) *
                    (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) *
                  (tourEntry (K := RatFunc K) (L.adj p q) * (gp : RatFunc K) * gq * gd ^ 3 * g1 * g2) := by rw [hpow]; ring
              _ = _ := by ring
          · push Not at hq
            let qR : R := ⟨q, hq.1, hq.2⟩
            rcases hdiff_pq p q with ⟨gd, hgd⟩
            let ex := (4 * s + 12 - 2 * a.1) + 4 - (e + 10)
            have hex_pos : 1 ≤ ex := by have := a.2; omega
            refine ⟨eps0 ^ ex * C0 (tourEntry (K := K) (L.adj p q)) * gp * lagRegR qR * C0 (w0 qR) ^ b.1 * gd ^ 3 * g1 * g2,
              by simp [zero_pow (by omega : ex ≠ 0)], ?_⟩
            have hq_lag : lagWt w q = t ^ 4 * (lagRegR qR : RatFunc K) := hlag_R qR
            have hq_w : w q = (C0 (w0 qR) : RatFunc K) := hw_R qR
            have hrhs : (t ^ e)⁻¹ * (tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ a.1 * w q ^ b.1 * (w q + w (wrOther b₁)) * (w p + w (wrOther b₂))) =
                (t ^ e)⁻¹ * tourEntry (K := RatFunc K) (L.adj p q) * (lagWt w p * w p ^ a.1) *
                  lagWt w q * w q ^ b.1 * (w p + w q) ^ 3 * (w q + w (wrOther b₁)) * (w p + w (wrOther b₂)) := by ring
            rw [hrhs, hgp, hq_lag, hgd, hg1, hg2, hq_w, mul_pow, inv_pow, ← pow_mul]
            simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
            have hpow : (t ^ e)⁻¹ * t ^ (4 * s + 12 - 2 * a.1) * t ^ 4 *
                (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = t ^ ex := by
              have hinv : (t ^ e)⁻¹ * (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = (t ^ (e + 10))⁻¹ := by
                rw [← mul_inv, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add, ← pow_add]
              calc
                (t ^ e)⁻¹ * t ^ (4 * s + 12 - 2 * a.1) * t ^ 4 * (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹
                  = t ^ ((4 * s + 12 - 2 * a.1) + 4) *
                      ((t ^ e)⁻¹ * (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) := by rw [pow_add]; ring
                _ = t ^ ((4 * s + 12 - 2 * a.1) + 4) * (t ^ (e + 10))⁻¹ := by rw [hinv]
                _ = t ^ ex := ht_sub _ _ (by have := a.2; omega)
            calc
              t ^ ex * tourEntry (K := RatFunc K) (L.adj p q) * (gp : RatFunc K) * lagRegR qR *
                  (C0 (w0 qR)) ^ b.1 * gd ^ 3 * g1 * g2
                = ((t ^ e)⁻¹ * t ^ (4 * s + 12 - 2 * a.1) * t ^ 4 * (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) *
                  (tourEntry (K := RatFunc K) (L.adj p q) * (gp : RatFunc K) * lagRegR qR *
                    (C0 (w0 qR)) ^ b.1 * gd ^ 3 * g1 * g2) := by rw [hpow]; ring
              _ = _ := by ring
        · push Not at hp
          let pR : R := ⟨p, hp.1, hp.2⟩
          by_cases hq : q = r₁ ∨ q = r₂
          · rcases hlag_pow_pole q hq b with ⟨gq, hgq⟩
            rcases hdiff_pq p q with ⟨gd, hgd⟩
            let ex := 4 + (4 * s + 12 - 2 * b.1) - (e + 10)
            have hex_pos : 1 ≤ ex := by have := b.2; omega
            refine ⟨eps0 ^ ex * C0 (tourEntry (K := K) (L.adj p q)) * lagRegR pR * C0 (w0 pR) ^ a.1 * gq * gd ^ 3 * g1 * g2,
              by simp [zero_pow (by omega : ex ≠ 0)], ?_⟩
            have hp_lag : lagWt w p = t ^ 4 * (lagRegR pR : RatFunc K) := hlag_R pR
            have hp_w : w p = (C0 (w0 pR) : RatFunc K) := hw_R pR
            have hrhs : (t ^ e)⁻¹ * (tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ a.1 * w q ^ b.1 * (w q + w (wrOther b₁)) * (w p + w (wrOther b₂))) =
                (t ^ e)⁻¹ * tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * w p ^ a.1 *
                  (lagWt w q * w q ^ b.1) * (w p + w q) ^ 3 * (w q + w (wrOther b₁)) * (w p + w (wrOther b₂)) := by ring
            rw [hrhs, hp_lag, hgq, hgd, hg1, hg2, hp_w, mul_pow, inv_pow, ← pow_mul]
            simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
            have hpow : (t ^ e)⁻¹ * t ^ 4 * t ^ (4 * s + 12 - 2 * b.1) *
                (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = t ^ ex := by
              have hinv : (t ^ e)⁻¹ * (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = (t ^ (e + 10))⁻¹ := by
                rw [← mul_inv, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add, ← pow_add]
              calc
                (t ^ e)⁻¹ * t ^ 4 * t ^ (4 * s + 12 - 2 * b.1) * (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹
                  = t ^ (4 + (4 * s + 12 - 2 * b.1)) *
                      ((t ^ e)⁻¹ * (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) := by rw [pow_add]; ring
                _ = t ^ (4 + (4 * s + 12 - 2 * b.1)) * (t ^ (e + 10))⁻¹ := by rw [hinv]
                _ = t ^ ex := ht_sub _ _ (by have := b.2; omega)
            calc
              t ^ ex * tourEntry (K := RatFunc K) (L.adj p q) * (lagRegR pR : RatFunc K) *
                  (C0 (w0 pR)) ^ a.1 * gq * gd ^ 3 * g1 * g2
                = ((t ^ e)⁻¹ * t ^ 4 * t ^ (4 * s + 12 - 2 * b.1) * (t ^ (2 * 3))⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) *
                  (tourEntry (K := RatFunc K) (L.adj p q) * (lagRegR pR : RatFunc K) *
                    (C0 (w0 pR)) ^ a.1 * gq * gd ^ 3 * g1 * g2) := by rw [hpow]; ring
              _ = _ := by ring
          · push Not at hq
            let qR : R := ⟨q, hq.1, hq.2⟩
            let ex := 4 - e
            have hex_pos : 1 ≤ ex := by omega
            refine ⟨eps0 ^ ex * C0 (tourEntry (K := K) (L.adj p q) * (w0 pR + w0 qR) ^ 3 * w0 pR ^ a.1 * w0 qR ^ b.1) *
                lagRegR pR * lagRegR qR * g1 * g2,
              by simp [zero_pow (by omega : ex ≠ 0)], ?_⟩
            have hp_lag : lagWt w p = t ^ 4 * (lagRegR pR : RatFunc K) := hlag_R pR
            have hq_lag : lagWt w q = t ^ 4 * (lagRegR qR : RatFunc K) := hlag_R qR
            have hp_w : w p = (C0 (w0 pR) : RatFunc K) := hw_R pR
            have hq_w : w q = (C0 (w0 qR) : RatFunc K) := hw_R qR
            rw [hg1, hg2, hp_lag, hq_lag, hp_w, hq_w]
            simp only [hC0_mul, hC0_pow, hC0_add, Subring.coe_mul, Subring.coe_add,
              SubmonoidClass.coe_pow, eps0_val, hteC]
            have hpow : (t ^ e)⁻¹ * t ^ 4 * t ^ 4 * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = t ^ ex := by
              have hinv : (t ^ e)⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ = (t ^ (e + 4))⁻¹ := by
                rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
              calc
                (t ^ e)⁻¹ * t ^ 4 * t ^ 4 * (t ^ 2)⁻¹ * (t ^ 2)⁻¹
                  = t ^ 8 * ((t ^ e)⁻¹ * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) := by ring
                _ = t ^ 8 * (t ^ (e + 4))⁻¹ := by rw [hinv]
                _ = t ^ (8 - (e + 4)) := ht_sub 8 (e + 4) (by omega)
                _ = t ^ ex := by congr 1; omega
            calc
              t ^ ex * (tourEntry (K := RatFunc K) (L.adj p q) * ((C0 (w0 pR) : RatFunc K) + C0 (w0 qR)) ^ 3 *
                  (C0 (w0 pR)) ^ a.1 * (C0 (w0 qR)) ^ b.1) * lagRegR pR * lagRegR qR * g1 * g2
                = ((t ^ e)⁻¹ * t ^ 4 * t ^ 4 * (t ^ 2)⁻¹ * (t ^ 2)⁻¹) *
                  (tourEntry (K := RatFunc K) (L.adj p q) * ((C0 (w0 pR) : RatFunc K) + C0 (w0 qR)) ^ 3 *
                    (C0 (w0 pR)) ^ a.1 * (C0 (w0 qR)) ^ b.1 * lagRegR pR * lagRegR qR * g1 * g2) := by rw [hpow]; ring
              _ = _ := by ring
      refine ⟨∑ p : V, ∑ q : V, (hterm p q).choose, ?_, ?_⟩
      · simp only [map_sum, B_lim_box, Matrix.of_apply, if_neg h11]
        exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => (hterm p q).choose_spec.1
      · rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => (hterm p q).choose_spec.2
  -- Assemble `A : Matrix Idx Idx (Reg0 K)` with `U * M * Uᵀ = A.map (Reg0 K).subtype`!
  let A : Matrix Idx Idx (Reg0 K) := Matrix.of fun x y =>
    match x, y with
    | Sum.inl ib₁, Sum.inl ib₂ => (hbox_reg ib₁ ib₂).choose
    | Sum.inl ib, Sum.inr cm => (hborder_reg ib cm).choose
    | Sum.inr cm, Sum.inl ib => (hborder_reg ib cm).choose
    | Sum.inr cm₁, Sum.inr cm₂ => (hcorner_reg cm₁ cm₂).choose
  have hscaled : U * M * Uᵀ = A.map (Reg0 K).subtype := by
    ext x y
    cases x with
    | inl ib₁ =>
      cases y with
      | inl ib₂ => exact (hbox_reg ib₁ ib₂).choose_spec.2.symm
      | inr cm => exact (hborder_reg ib₁ cm).choose_spec.2.symm
    | inr cm =>
      cases y with
      | inl ib =>
        have hsym : (U * M * Uᵀ) (Sum.inr cm) (Sum.inl ib) = (U * M * Uᵀ) (Sum.inl ib) (Sum.inr cm) := by
          rw [hUMUT, hUMUT]
        rw [hsym]; exact (hborder_reg ib cm).choose_spec.2.symm
      | inr cm₂ => exact (hcorner_reg cm cm₂).choose_spec.2.symm
  -- Evaluate `(A.map eval0).det ≠ 0` by reindexing into `(U₁ ⊕ L₁) ⊕ (U₂ ⊕ L₂)`!
  refine det_ne_zero_of_scaled_reg0 M U Uᵀ A hscaled ?_
  have hevA : A.map eval0 = Matrix.fromBlocks B_lim_box L_lim L_limᵀ 0 := by
    ext x y
    cases x with
    | inl ib₁ =>
      cases y with
      | inl ib₂ => exact (hbox_reg ib₁ ib₂).choose_spec.1
      | inr cm => exact (hborder_reg ib₁ cm).choose_spec.1
    | inr cm =>
      cases y with
      | inl ib => exact (hborder_reg ib cm).choose_spec.1
      | inr cm₂ => exact (hcorner_reg cm cm₂).choose_spec.1
  rw [hevA]
  let n1 := (s + 1) * 2
  let e1_dim : Fin (2 * s + 1 + 1) ≃ Fin n1 := finCongr (by omega)
  let Blk1 := Fin n1 ⊕ Fin n1
  let Blk2 := Fin (2 * s + 1 + 1) ⊕ Fin (s2 * 2)
  let eIdx : (Blk1 ⊕ Blk2) ≃ Idx :=
    { toFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl (e1_dim.symm i, 0)
        | Sum.inl (Sum.inr k) =>
            let cm := finProdFinEquiv.symm k
            Sum.inr (Fin.castAdd s2 cm.1, cm.2)
        | Sum.inr (Sum.inl i) => Sum.inl (i, 1)
        | Sum.inr (Sum.inr k) =>
            let cm := finProdFinEquiv.symm k
            Sum.inr (Fin.natAdd (s + 1) cm.1, cm.2)
      invFun := fun
        | Sum.inl (i, b) => if b = 0 then Sum.inl (Sum.inl (e1_dim i)) else Sum.inr (Sum.inl i)
        | Sum.inr (c, m) =>
            Fin.addCases
              (fun c₁ => Sum.inl (Sum.inr (finProdFinEquiv (c₁, m))))
              (fun c₂ => Sum.inr (Sum.inr (finProdFinEquiv (c₂, m))))
              c
      left_inv := fun
        | Sum.inl (Sum.inl i) => by simp
        | Sum.inl (Sum.inr k) => by
            simp only [Fin.addCases_left, Prod.mk.eta, Equiv.apply_symm_apply]
        | Sum.inr (Sum.inl i) => by simp
        | Sum.inr (Sum.inr k) => by
            simp only [Fin.addCases_right, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun
        | Sum.inl (i, b) => by fin_cases b <;> simp
        | Sum.inr (c, m) => by
            induction c using Fin.addCases with
            | left c₁ => simp only [Fin.addCases_left, Equiv.symm_apply_apply]
            | right c₂ => simp only [Fin.addCases_right, Equiv.symm_apply_apply] }
  -- Show reindexed matrix is block-diagonal `diag(M₁, M₂)`!
  let M₁ : Matrix Blk1 Blk1 K :=
    Matrix.fromBlocks 0 (c₁ • HmatSq w0 2 (fun c q => ind (Fin.castAdd s2 c) q.1))
      (c₁ • HmatSq w0 2 (fun c q => ind (Fin.castAdd s2 c) q.1))ᵀ 0
  let Q₀ := codimBdyMat L_R w0 (fun q => L.adj q.1 r₂) (2 * s + 1) (s2 * 2)
    (fun k q => ind (Fin.natAdd (s + 1) (finProdFinEquiv.symm k).1) q.1)
    (fun k => (finProdFinEquiv.symm k).2.1)
  let D₂ : Matrix Blk2 Blk2 K :=
    Matrix.diagonal fun | Sum.inl _ => α₂⁻¹ | Sum.inr _ => c₂ * α₂
  let M₂ : Matrix Blk2 Blk2 K := D₂ * Q₀ * D₂
  have hreidx : (Matrix.fromBlocks B_lim_box L_lim L_limᵀ 0).reindex eIdx.symm eIdx.symm =
      Matrix.fromBlocks M₁ 0 0 M₂ := by
    have hD2_mul : ∀ x y : Blk2, M₂ x y =
        (match x with | Sum.inl _ => α₂⁻¹ | Sum.inr _ => c₂ * α₂) * Q₀ x y *
        (match y with | Sum.inl _ => α₂⁻¹ | Sum.inr _ => c₂ * α₂) := fun x y => by
      simp only [M₂, D₂, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ext x y
    rcases x with (i₁ | k₁) | (i₂ | k₂) <;> rcases y with (j₁ | l₁) | (j₂ | l₂)
    · -- `(U₁, U₁) = 0`
      simp [eIdx, M₁, B_lim_box]
    · -- `(U₁, L₁) = c₁ • HmatSq`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, L_lim, Matrix.of_apply,
        Fin.addCases_left, ↓reduceIte, M₁, Matrix.smul_apply, smul_eq_mul, HmatSq, Hmat,
        Equiv.refl_symm, Equiv.refl_apply]
      have hi : (e1_dim.symm i₁).1 = i₁.1 := rfl
      rw [hi]
    · -- `(U₁, U₂) = 0`
      simp [eIdx, B_lim_box]
    · -- `(U₁, L₂) = 0`
      simp [eIdx, L_lim, Fin.addCases_right]
    · -- `(L₁, U₁) = (c₁ • HmatSq)ᵀ`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
        L_lim, Matrix.of_apply, Fin.addCases_left, ↓reduceIte, M₁, Matrix.smul_apply, smul_eq_mul,
        HmatSq, Hmat, Equiv.refl_symm, Equiv.refl_apply]
      have hj : (e1_dim.symm j₁).1 = j₁.1 := rfl
      rw [hj]
    · -- `(L₁, L₁) = 0`
      simp [eIdx, M₁]
    · -- `(L₁, U₂) = 0`
      simp [eIdx, L_lim, Fin.addCases_left]
    · -- `(L₁, L₂) = 0`
      simp [eIdx]
    · -- `(U₂, U₁) = 0`
      simp [eIdx, B_lim_box]
    · -- `(U₂, L₁) = 0`
      simp [eIdx, L_lim, Fin.addCases_left]
    · -- `(U₂, U₂) = α₂⁻² * bdyBoxMat`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, B_lim_box, Matrix.of_apply,
        and_self, ↓reduceIte, hD2_mul, Q₀, codimBdyMat]
      rw [sq, mul_inv]; ring
    · -- `(U₂, L₂) = c₂ * H₂`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, L_lim, Matrix.of_apply,
        Fin.addCases_right, ↓reduceIte, hD2_mul, Q₀, codimBdyMat, genBorderColMat]
      have hcan : α₂⁻¹ * α₂ = 1 := inv_mul_cancel₀ hα₂
      calc
        c₂ * ∑ q : R, tourEntry (K := K) (ind (Fin.natAdd (s + 1) (finProdFinEquiv.symm l₂).1) q.1) *
            lagWt w0 q * w0 q ^ (i₂.1 + (finProdFinEquiv.symm l₂).2.1)
          = (α₂⁻¹ * α₂) * (c₂ * ∑ q : R, tourEntry (K := K) (ind (Fin.natAdd (s + 1) (finProdFinEquiv.symm l₂).1) q.1) *
              lagWt w0 q * w0 q ^ (i₂.1 + (finProdFinEquiv.symm l₂).2.1)) := by rw [hcan, one_mul]
        _ = _ := by ring
    · -- `(L₂, U₁) = 0`
      simp [eIdx, L_lim, Fin.addCases_right]
    · -- `(L₂, L₁) = 0`
      simp [eIdx]
    · -- `(L₂, U₂) = c₂ * H₂ᵀ`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
        L_lim, Matrix.of_apply, Fin.addCases_right, ↓reduceIte, hD2_mul, Q₀, codimBdyMat, genBorderColMat]
      have hcan : α₂⁻¹ * α₂ = 1 := inv_mul_cancel₀ hα₂
      calc
        c₂ * ∑ q : R, tourEntry (K := K) (ind (Fin.natAdd (s + 1) (finProdFinEquiv.symm k₂).1) q.1) *
            lagWt w0 q * w0 q ^ (j₂.1 + (finProdFinEquiv.symm k₂).2.1)
          = (α₂⁻¹ * α₂) * (c₂ * ∑ q : R, tourEntry (K := K) (ind (Fin.natAdd (s + 1) (finProdFinEquiv.symm k₂).1) q.1) *
              lagWt w0 q * w0 q ^ (j₂.1 + (finProdFinEquiv.symm k₂).2.1)) := by rw [hcan, one_mul]
        _ = _ := by ring
    · -- `(L₂, L₂) = 0`
      simp [eIdx, hD2_mul, Q₀, codimBdyMat]
  rw [← Matrix.det_reindex_self eIdx.symm, hreidx, Matrix.det_fromBlocks_zero₁₂]
  have hM₁_ne : M₁.det ≠ 0 := by
    rw [det_fromBlocks_offdiag_char2, Matrix.det_smul]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₁_ne) hH₁) (mul_ne_zero (pow_ne_zero _ hc₁_ne) hH₁)
  have hD₂_ne : D₂.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
    cases x
    · exact inv_ne_zero hα₂
    · exact mul_ne_zero hc₂_ne hα₂
  have hM₂_ne : M₂.det ≠ 0 := by
    simp only [M₂, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hD₂_ne hQ) hD₂_ne
  exact mul_ne_zero hM₁_ne hM₂_ne

end AsymmetricTwoTargetLimit

end Harborth.Paper2
