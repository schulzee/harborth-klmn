/-
Paper 2 — Steps 4–5 of Theorem 1.24 (`N = 4s + 6`, ALL `s ≥ 1`) &
Grand-Slam Theorem 1.25 (`e₂ = 2` and `e₁ = 2` for ALL `N ≥ 5`)
(`ConjdE2Eq2_Thm124_125.lean`)

Completes the 100% pure-math Lean 4 formalization of **Conjecture D at `e₂ = 2`** (and by
exact reversal duality, **`e₁ = 2`**) for **EVERY `N ≥ 5` and EVERY `N`-tournament `L`**,
over BOTH `𝔽₂(w₁, ..., w_N)` AND `ℚ(w₁, ..., w_N)`:

  - **Section 1 (`det_augF2Mat_lastCases_eq_dot` & `exists_alpha_of_affColIndep`):**
    Cofactor expansion of `augF2Mat` along the last column over `ZMod 2`, and unique affine-base
    coordinate extraction `∑ α_y = 1`, `x_bit a = ∑ α_y v a y`.
  - **Section 2 (Step 4 — `step4LimitDMat` & `step4_t_infty`):**
    Scales `B₁'` to `∞` (`w_y = w1 y * t⁻¹`) on `B₃ ⊕ B₁`, factoring `augBorderMat2s` into
    `hankelBorderMat(B₃) * hankelBorderMat(B₁)` and reducing `minorD2s` to `step4LimitDMat`.
  - **Section 3 (Step 5 — `step5_zeta_infty`, `step5_D_witness`, `step5_Psi_witness`):**
    Sends `w3 x_* = ζ⁻¹ → ∞` in `B₃`, invoking `det_hankelBorder_exact` + Lemma 2.1
    (`det_shifted_schur_vandermonde`) to construct explicit char-2 non-vanishing witnesses for
    `D₁`, `D₂`, and `Ψ = D₂ A₁ + D₁ A₂`.
  - **Section 4 (`embed_D_Psi_genField`):**
    Clears Lagrange denominators via `deltaComplPoly` to transport the 3 witnesses simultaneously
    into the single generic point `genNodes (2s + 3) (ZMod 2)`.
  - **Section 5 (Theorem 1.24 — `conjd_4s_plus_6`, ALL `s ≥ 1`):**
    Connects Lemma 1.1 → Lemma 1.2 → Steps 5, 4, 3, 2, 1 → `biform_nondeg_of_b3_det_ne_zero`.
  - **Section 6 (Grand-Slam Theorem 1.25 — `conjd_e2_eq_2_all_N` & `conjd_e1_eq_2_all_N`):**
    Unifies Base Cases `N = 5, 6, 7` with ALL 4 mod-4 residue classes (`4s + 5`, `4s + 6`,
    `4s + 7`, `4s + 8`) + exact reversal duality for ALL `N ≥ 5`, over BOTH `𝔽₂(w)` AND `ℚ(w)`!

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import ConjdE2Eq2_4s6_AllN
import ConjdE2Eq2_BaseCases

open scoped BigOperators Matrix
open Polynomial

namespace Harborth.Paper2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Section 1: Cofactor Expansion of `augF2Mat` & Affine Coordinate Extraction -/

section CofactorAndAffine

/-- **Cofactor Expansion of `augF2Mat` along the last column over `ZMod 2`:**
If for every `x : B₃` and every bijection `eB3x : Fin (s + 1) ≃ {y : B₃ // y ≠ x}` we have
`(augF2Mat eB3x (fun j y => E j y.1)).det = c3 x`, then
`(augF2Mat eB₃ (Fin.lastCases h E)).det = ∑ x : B₃, c3 x * h x`! -/
lemma det_augF2Mat_lastCases_eq_dot {B₃ : Type*} [Fintype B₃] [DecidableEq B₃] {s : ℕ}
    (eB₃ : Fin (s + 2) ≃ B₃) (E : Fin s → B₃ → ZMod 2) (h : B₃ → ZMod 2) (c3 : B₃ → ZMod 2)
    (hc_minor : ∀ (x : B₃) (eB3x : Fin (s + 1) ≃ {y : B₃ // y ≠ x}),
      (augF2Mat eB3x (fun j y => E j y.1)).det = c3 x) :
    (augF2Mat eB₃ (Fin.lastCases h E)).det = ∑ x : B₃, c3 x * h x := by
  let M : Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2) := augF2Mat eB₃ (Fin.lastCases h E)
  rw [show (augF2Mat eB₃ (Fin.lastCases h E)).det = M.det from rfl]
  rw [Matrix.det_succ_column M (Fin.last (s + 1))]
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  rw [← eB₃.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hneg1, one_pow, one_mul]
  have hcol_last : M i (Fin.last (s + 1)) = h (eB₃ i) := by
    simp only [M, augF2Mat, Matrix.of_apply, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
  rw [hcol_last]
  have hne_y : ∀ y : {y : B₃ // y ≠ eB₃ i}, eB₃.symm y.1 ≠ i := fun y heq =>
    y.2 ((eB₃.symm_apply_eq).mp heq)
  let eB3x : Fin (s + 1) ≃ {y : B₃ // y ≠ eB₃ i} :=
    { toFun := fun k => ⟨eB₃ (i.succAbove k), fun heq => Fin.succAbove_ne i k (eB₃.injective heq)⟩
      invFun := fun y => (Fin.exists_succAbove_eq (hne_y y)).choose
      left_inv := fun k => by
        have hspec := (Fin.exists_succAbove_eq (hne_y ⟨eB₃ (i.succAbove k), fun heq => Fin.succAbove_ne i k (eB₃.injective heq)⟩)).choose_spec
        exact Fin.succAbove_right_injective (hspec.trans (eB₃.symm_apply_apply (i.succAbove k)))
      right_inv := fun y => by
        apply Subtype.ext
        have hspec := (Fin.exists_succAbove_eq (hne_y y)).choose_spec
        simpa using congrArg eB₃ hspec }
  have hsub : M.submatrix i.succAbove (Fin.last (s + 1)).succAbove = augF2Mat eB3x (fun j y => E j y.1) := by
    ext r c
    simp only [M, augF2Mat, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last]
    refine Fin.cases ?_ ?_ c
    · simp only [Fin.castSucc_zero, Fin.cases_zero]
    · intro j
      rw [show (j.succ : Fin (s + 1)).castSucc = (j.castSucc : Fin (s + 1)).succ from rfl]
      simp only [Fin.cases_succ, Fin.lastCases_castSucc, eB3x, Equiv.coe_fn_mk]
  rw [hsub, hc_minor (eB₃ i) eB3x, mul_comm]

/-- **Unique Affine-Base Coordinate Extraction (`exists_alpha_of_affColIndep`):**
If `|U| = s + 1` and `v : Fin s → U → ZMod 2` is affinely column-independent (`AffColIndep v`),
then for ANY `x_bit : Fin s → ZMod 2`, there exists `α : U → ZMod 2` with
`∑ y : U, α y = 1` and `∀ a : Fin s, x_bit a = ∑ y : U, α y * v a y`! -/
lemma exists_alpha_of_affColIndep {U : Type*} [Fintype U] [DecidableEq U] {s : ℕ}
    (eU : Fin (s + 1) ≃ U) (v : Fin s → U → ZMod 2) (hInd : AffColIndep v)
    (x_bit : Fin s → ZMod 2) :
    ∃ α : U → ZMod 2, (∑ y : U, α y) = 1 ∧ ∀ a : Fin s, x_bit a = ∑ y : U, α y * v a y := by
  let M : Matrix (Fin (s + 1)) (Fin (s + 1)) (ZMod 2) := (augF2Mat eU v)ᵀ
  have hdet : M.det = 1 := by
    rw [Matrix.det_transpose]
    exact augF2Mat_det_eq_one_of_affColIndep eU v hInd
  have hunit : IsUnit M.det := by rw [hdet]; exact isUnit_one
  let rhs : Fin (s + 1) → ZMod 2 := Fin.cases 1 x_bit
  let u : Fin (s + 1) → ZMod 2 := M⁻¹ *ᵥ rhs
  have hMu : M *ᵥ u = rhs := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  refine ⟨fun y => u (eU.symm y), ?_, ?_⟩
  · have h0 := congrFun hMu 0
    simp only [Matrix.mulVec, dotProduct, M, Matrix.transpose_apply, augF2Mat, Matrix.of_apply,
      Fin.cases_zero, one_mul, rhs] at h0
    rw [← eU.sum_comp]; simpa using h0
  · intro a
    have ha := congrFun hMu a.succ
    simp only [Matrix.mulVec, dotProduct, M, Matrix.transpose_apply, augF2Mat, Matrix.of_apply,
      Fin.cases_succ, rhs] at ha
    rw [← eU.sum_comp, ← ha]
    refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]

/-- For ANY nonzero vector `α : U → ZMod 2` (`∑ α = 1`), the `𝔽₂`-linear combination
`∑ y : U, tourEntry (α y) * genNodes (s + 1) (ZMod 2) (eU.symm y)` is NONZERO in `GenField (s + 1) (ZMod 2)`! -/
lemma genNodes_linear_ne_zero_of_sum_one {U : Type*} [Fintype U] [DecidableEq U] {s : ℕ}
    (eU : Fin (s + 1) ≃ U) (α : U → ZMod 2) (hα_sum : (∑ y : U, α y) = 1) :
    (∑ y : U, tourEntry (K := GenField (s + 1) (ZMod 2)) (α y) *
      genNodes (s + 1) (ZMod 2) (eU.symm y)) ≠ 0 := by
  have hex : ∃ y₀ : U, α y₀ = 1 := by
    by_contra hall
    push Not at hall
    have h0 : (∑ y : U, α y) = 0 := Finset.sum_eq_zero fun y _ => by
      have hz : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
      exact hz _ (hall y)
    rw [h0] at hα_sum; exact absurd hα_sum (by decide)
  rcases hex with ⟨y₀, hy₀⟩
  let P : MvPolynomial (Fin (s + 1)) (ZMod 2) :=
    ∑ y : U, MvPolynomial.C (α y) * MvPolynomial.X (eU.symm y)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (eU.symm y₀) 1)) h0
    rw [MvPolynomial.coeff_zero] at hc
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
    rw [Finset.sum_eq_single y₀] at hc
    · simp only [↓reduceIte, mul_one, hy₀] at hc; exact absurd hc (by decide)
    · intro y _ hy
      have hne : Finsupp.single (eU.symm y) 1 ≠ Finsupp.single (eU.symm y₀) 1 := fun heq => by
        have h1 := congrFun (congrArg DFunLike.coe heq) (eU.symm y)
        have hne' : eU.symm y₀ ≠ eU.symm y := fun h => hy (eU.symm.injective h.symm)
        simp only [Finsupp.single_eq_same, Finsupp.single_apply, if_neg hne'] at h1
        exact absurd h1 (by decide)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ y₀) h
  have halg : algebraMap (MvPolynomial (Fin (s + 1)) (ZMod 2)) (GenField (s + 1) (ZMod 2)) P =
      ∑ y : U, tourEntry (K := GenField (s + 1) (ZMod 2)) (α y) *
        genNodes (s + 1) (ZMod 2) (eU.symm y) := by
    simp only [P, map_sum, map_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hC : algebraMap (MvPolynomial (Fin (s + 1)) (ZMod 2)) (GenField (s + 1) (ZMod 2)) (MvPolynomial.C (α y)) =
        tourEntry (K := GenField (s + 1) (ZMod 2)) (α y) := by
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz2 (α y) with h | h <;> simp [h, tourEntry]
    rw [hC]; rfl
  rw [← halg]
  intro h0
  exact hP_ne (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))

end CofactorAndAffine

/-! ### Section 2: Step 4 — Scaling `B₁'` to `∞` on `B₃ ⊕ B₁` -/

section Step4Scaling

/-- The `2s × 2s` limit matrix `L_D(w3, w1; E3, E1)` obtained from `minorD2s` when `B₁` is scaled
to `∞` via `w (Sum.inl x) = w3 x` and `w (Sum.inr y) = w1 y * t⁻¹` (`t → 0`). -/
noncomputable def step4LimitDMat {B₃ B₁ K : Type*} [Fintype B₃] [DecidableEq B₃]
    [Fintype B₁] [DecidableEq B₁] [Field K]
    (w3 : B₃ → K) (w1 : B₁ → K) (s : ℕ)
    (E3 : Fin s → B₃ → ZMod 2) (E1 : Fin s → B₁ → ZMod 2) :
    Matrix (Fin (2 * s)) (Fin (2 * s)) K :=
  Matrix.of fun a cm =>
    let m := (finProdFinEquiv.symm cm).1
    let c := (finProdFinEquiv.symm cm).2
    let P₁ := ∏ y : B₁, w1 y
    (if a.1 ≤ s then
      P₁⁻¹ * ∑ x : B₃, tourEntry (K := K) (E3 c x) * lagWt w3 x * w3 x ^ (a.1 + m.1)
    else 0) +
    (if s ≤ a.1 ∧ m.1 = 1 then
      if a.1 = s then
        ∑ y : B₁, tourEntry (K := K) (E1 c y) * lagWt w1 y * (w1 y)⁻¹
      else
        ∑ y : B₁, tourEntry (K := K) (E1 c y) * lagWt w1 y * w1 y ^ (a.1 - (s + 1))
    else 0)

/-- **Step 4 Master Limit (`step4_t_infty`):**
On `B₃ ⊕ B₁` (`|B₃| = s + 2`, `|B₁| = s + 1`, `s ≥ 1`), setting `w (Sum.inl x) = C0 (w3 x)` and
`w (Sum.inr y) = C0 (w1 y) * t⁻¹` in `RatFunc K` gives uniform exponents `E_D, E_A : ℕ` such that:
1. For EVERY `E : Fin s → (B₃ ⊕ B₁) → ZMod 2`, `minorD2s w s E = t ^ E_D * D_reg` with
   `eval0 D_reg = (step4LimitDMat w3 w1 s (E · ∘ inl) (E · ∘ inr)).det`.
2. For EVERY `E, h`, `(augBorderMat2s w s E h).det = t ^ E_A * A_reg` with
   `eval0 A_reg = (∏ y, w1 y)⁻¹ ^ (s + 1) * (hankelBorderMat w3 (s + 1) (Fin.lastCases (h ∘ inl) (E · ∘ inl))).det * (hankelBorderMat w1 s (E · ∘ inr)).det`! -/
lemma step4_t_infty {B₃ B₁ K : Type*} [Fintype B₃] [DecidableEq B₃] [Fintype B₁] [DecidableEq B₁]
    [Field K] [CharP K 2] {s : ℕ} (hs : 1 ≤ s)
    (hB3 : Fintype.card B₃ = s + 2) (hB1 : Fintype.card B₁ = s + 1)
    (w3 : B₃ → K) (hw3 : Function.Injective w3)
    (w1 : B₁ → K) (hw1 : Function.Injective w1) (hw1_ne : ∀ y : B₁, w1 y ≠ 0) :
    ∃ (w : (B₃ ⊕ B₁) → RatFunc K) (E_D E_A : ℕ),
      Function.Injective w ∧
      (∀ E : Fin s → (B₃ ⊕ B₁) → ZMod 2,
        ∃ D_reg : Reg0 K,
          eval0 D_reg = (step4LimitDMat w3 w1 s (fun c x => E c (Sum.inl x)) (fun c y => E c (Sum.inr y))).det ∧
          minorD2s w s E = (RatFunc.X : RatFunc K) ^ E_D * (D_reg : RatFunc K)) ∧
      (∀ (E : Fin s → (B₃ ⊕ B₁) → ZMod 2) (h : (B₃ ⊕ B₁) → ZMod 2),
        ∃ A_reg : Reg0 K,
          eval0 A_reg = (∏ y : B₁, w1 y)⁻¹ ^ (s + 1) *
            (hankelBorderMat w3 (s + 1) (Fin.lastCases (fun x => h (Sum.inl x)) (fun c x => E c (Sum.inl x)))).det *
            (hankelBorderMat w1 s (fun c y => E c (Sum.inr y))).det ∧
          (augBorderMat2s w s E h).det = (RatFunc.X : RatFunc K) ^ E_A * (A_reg : RatFunc K)) := by
  let t : RatFunc K := RatFunc.X
  have ht_eps : (eps0 (K := K) : RatFunc K) = t := eps0_val
  have ht_ne : t ≠ 0 := by rw [← ht_eps]; exact eps0_ne_zero
  let w : (B₃ ⊕ B₁) → RatFunc K := fun
    | Sum.inl x => C0 (w3 x)
    | Sum.inr y => (C0 (w1 y) : RatFunc K) * t⁻¹
  have hw_inj : Function.Injective w := by
    intro a b hab
    rcases a with x | y <;> rcases b with x' | y'
    · have hev := congrArg eval0 (Subtype.ext hab : (C0 (w3 x) : Reg0 K) = C0 (w3 x'))
      simp only [eval0_C0] at hev; exact congrArg Sum.inl (hw3 hev)
    · have hmul : (C0 (w1 y') : RatFunc K) = C0 (w3 x) * t := by
        have := congrArg (· * t) hab.symm
        rwa [mul_assoc, inv_mul_cancel₀ ht_ne, mul_one] at this
      have hev := congrArg eval0 (Subtype.ext (by simp only [Subring.coe_mul, ht_eps]; exact hmul) :
        (C0 (w1 y') : Reg0 K) = C0 (w3 x) * eps0)
      simp only [eval0_C0, map_mul, eval0_eps0, mul_zero] at hev
      exact absurd hev (hw1_ne y')
    · have hmul : (C0 (w1 y) : RatFunc K) = C0 (w3 x') * t := by
        have := congrArg (· * t) hab
        rwa [mul_assoc, inv_mul_cancel₀ ht_ne, mul_one] at this
      have hev := congrArg eval0 (Subtype.ext (by simp only [Subring.coe_mul, ht_eps]; exact hmul) :
        (C0 (w1 y) : Reg0 K) = C0 (w3 x') * eps0)
      simp only [eval0_C0, map_mul, eval0_eps0, mul_zero] at hev
      exact absurd hev (hw1_ne y)
    · have h1 : (C0 (w1 y) : RatFunc K) = C0 (w1 y') := mul_right_cancel₀ (inv_ne_zero ht_ne) hab
      have hev := congrArg eval0 (Subtype.ext h1 : (C0 (w1 y) : Reg0 K) = C0 (w1 y'))
      simp only [eval0_C0] at hev; exact congrArg Sum.inr (hw1 hev)
  have hteC : ∀ z : ZMod 2, (C0 (tourEntry (K := K) z) : RatFunc K) = tourEntry (K := RatFunc K) z := fun z => by
    rw [C0_val, tourEntry_map]
  have hC0_mul : ∀ a b : K, (C0 (a * b) : RatFunc K) = C0 a * C0 b := fun a b => by
    rw [C0_val, C0_val, C0_val, map_mul]
  have hC0_add : ∀ a b : K, (C0 (a + b) : RatFunc K) = C0 a + C0 b := fun a b => by
    rw [C0_val, C0_val, C0_val, map_add]
  have hC0_pow : ∀ (a : K) (k : ℕ), (C0 (a ^ k) : RatFunc K) = (C0 a : RatFunc K) ^ k := fun a k => by
    rw [C0_val, C0_val, map_pow]
  have ht_sub : ∀ a b : ℕ, b ≤ a → t ^ a * (t ^ b)⁻¹ = t ^ (a - b) := fun a b hba => by
    have hsp : t ^ a = t ^ (a - b) * t ^ b := by rw [← pow_add]; congr 1; omega
    rw [hsp, mul_assoc, mul_inv_cancel₀ (pow_ne_zero b ht_ne), mul_one]
  -- Exact `lagWt w` on `Sum.inl x` (`O(t^{s + 1})`) and `Sum.inr y` (`O(t^{2s + 2})`):
  let P₁ : K := ∏ y : B₁, w1 y
  have hP₁_ne : P₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => hw1_ne y
  let f31 : B₃ → B₁ → Reg0 K := fun x y => C0 (w1 y) + eps0 * C0 (w3 x)
  have hf31_ev : ∀ x y, eval0 (f31 x y) = w1 y := fun x y => by
    simp only [f31, map_add, map_mul, eval0_C0, eval0_eps0, zero_mul, add_zero]
  have hxy_diff : ∀ x y, w (Sum.inl x) + w (Sum.inr y) = (f31 x y : RatFunc K) * t⁻¹ := fun x y => by
    simp only [w, f31, Subring.coe_add, Subring.coe_mul, ht_eps]
    calc (C0 (w3 x) : RatFunc K) + C0 (w1 y) * t⁻¹
        = (C0 (w3 x) : RatFunc K) * (t * t⁻¹) + C0 (w1 y) * t⁻¹ := by rw [mul_inv_cancel₀ ht_ne, mul_one]
      _ = _ := by ring
  let prodF31 : B₃ → Reg0 K := fun x => ∏ y : B₁, f31 x y
  have hprodF31_ev : ∀ x, eval0 (prodF31 x) = P₁ := fun x => by
    simp only [prodF31, map_prod, hf31_ev, P₁]
  have hprodF31_ne : ∀ x, eval0 (prodF31 x) ≠ 0 := fun x => by rw [hprodF31_ev]; exact hP₁_ne
  let lagReg3 : B₃ → Reg0 K := fun x => C0 (lagWt w3 x) * invReg0 (prodF31 x) (hprodF31_ne x)
  have hlagReg3_ev : ∀ x, eval0 (lagReg3 x) = lagWt w3 x * P₁⁻¹ := fun x => by
    simp only [lagReg3, map_mul, eval0_C0, eval0_invReg0, hprodF31_ev]
  have hlag_inl : ∀ x : B₃, lagWt w (Sum.inl x) = (lagReg3 x : RatFunc K) * t ^ (s + 1) := fun x => by
    unfold lagWt; simp_rw [char2_sub_eq_add]
    have hsplit : (∏ p ∈ (Finset.univ : Finset (B₃ ⊕ B₁)).erase (Sum.inl x), (w (Sum.inl x) + w p)) =
        (∏ x' ∈ (Finset.univ : Finset B₃).erase x, (w (Sum.inl x) + w (Sum.inl x'))) *
        (∏ y : B₁, (w (Sum.inl x) + w (Sum.inr y))) := by
      have hdisj : Disjoint (((Finset.univ : Finset B₃).erase x).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((Finset.univ : Finset B₁).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_map.mp h1 with ⟨x', _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨y, _, h⟩
        cases h
      have heq : (Finset.univ : Finset (B₃ ⊕ B₁)).erase (Sum.inl x) =
          (((Finset.univ : Finset B₃).erase x).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
          ((Finset.univ : Finset B₁).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        ext p; rcases p with x' | y <;> simp [Finset.mem_erase]
      rw [heq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl
    have hP1 : (∏ x' ∈ (Finset.univ : Finset B₃).erase x, (w (Sum.inl x) + w (Sum.inl x'))) =
        (C0 (∏ x' ∈ (Finset.univ : Finset B₃).erase x, (w3 x + w3 x')) : RatFunc K) := by
      rw [C0_val, map_prod]
      exact Finset.prod_congr rfl fun x' _ => by simp only [w, C0_val, map_add]
    have hP2 : (∏ y : B₁, (w (Sum.inl x) + w (Sum.inr y))) = (prodF31 x : RatFunc K) * (t ^ (s + 1))⁻¹ := by
      simp_rw [hxy_diff x, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hB1, inv_pow]
      simp only [prodF31, SubmonoidClass.coe_finsetProd]
    have hlag0 : (C0 (lagWt w3 x) : RatFunc K) =
        ((C0 (∏ x' ∈ (Finset.univ : Finset B₃).erase x, (w3 x + w3 x')) : RatFunc K))⁻¹ := by
      rw [C0_val, C0_val, lagWt, map_inv₀, map_prod, map_prod]
      congr 1; exact Finset.prod_congr rfl fun x' _ => by rw [char2_sub_eq_add]
    rw [hsplit, hP1, hP2, mul_inv, mul_inv, inv_inv]
    simp only [lagReg3, Subring.coe_mul, invReg0_val, hlag0]; ring
  let prodF13 : B₁ → Reg0 K := fun y => ∏ x : B₃, f31 x y
  have hprodF13_ev : ∀ y, eval0 (prodF13 y) = w1 y ^ (s + 2) := fun y => by
    simp only [prodF13, map_prod, hf31_ev, Finset.prod_const, Finset.card_univ, hB3]
  have hprodF13_ne : ∀ y, eval0 (prodF13 y) ≠ 0 := fun y => by rw [hprodF13_ev]; exact pow_ne_zero _ (hw1_ne y)
  let lagReg1 : B₁ → Reg0 K := fun y => C0 (lagWt w1 y) * invReg0 (prodF13 y) (hprodF13_ne y)
  have hlagReg1_ev : ∀ y, eval0 (lagReg1 y) = lagWt w1 y * (w1 y ^ (s + 2))⁻¹ := fun y => by
    simp only [lagReg1, map_mul, eval0_C0, eval0_invReg0, hprodF13_ev]
  have hlag_inr : ∀ y : B₁, lagWt w (Sum.inr y) = (lagReg1 y : RatFunc K) * t ^ (2 * s + 2) := fun y => by
    unfold lagWt; simp_rw [char2_sub_eq_add]
    have hsplit : (∏ p ∈ (Finset.univ : Finset (B₃ ⊕ B₁)).erase (Sum.inr y), (w (Sum.inr y) + w p)) =
        (∏ x : B₃, (w (Sum.inr y) + w (Sum.inl x))) *
        (∏ y' ∈ (Finset.univ : Finset B₁).erase y, (w (Sum.inr y) + w (Sum.inr y'))) := by
      have hdisj : Disjoint ((Finset.univ : Finset B₃).map ⟨Sum.inl, Sum.inl_injective⟩)
          (((Finset.univ : Finset B₁).erase y).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_map.mp h1 with ⟨x, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨y', _, h⟩
        cases h
      have heq : (Finset.univ : Finset (B₃ ⊕ B₁)).erase (Sum.inr y) =
          ((Finset.univ : Finset B₃).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
          (((Finset.univ : Finset B₁).erase y).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        ext p; rcases p with x | y' <;> simp [Finset.mem_erase]
      rw [heq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl
    have hP1 : (∏ x : B₃, (w (Sum.inr y) + w (Sum.inl x))) = (prodF13 y : RatFunc K) * (t ^ (s + 2))⁻¹ := by
      have hrew : ∀ x : B₃, w (Sum.inr y) + w (Sum.inl x) = (f31 x y : RatFunc K) * t⁻¹ := fun x => by
        rw [add_comm]; exact hxy_diff x y
      simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hB3, inv_pow]
      simp only [prodF13, SubmonoidClass.coe_finsetProd]
    have hP2 : (∏ y' ∈ (Finset.univ : Finset B₁).erase y, (w (Sum.inr y) + w (Sum.inr y'))) =
        (C0 (∏ y' ∈ (Finset.univ : Finset B₁).erase y, (w1 y + w1 y')) : RatFunc K) * (t ^ s)⁻¹ := by
      have hrew : ∀ y' : B₁, w (Sum.inr y) + w (Sum.inr y') = (C0 (w1 y + w1 y') : RatFunc K) * t⁻¹ := fun y' => by
        simp only [w, hC0_add]; ring
      have hcard_er : ((Finset.univ : Finset B₁).erase y).card = s := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hB1]; omega
      simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, hcard_er, inv_pow]
      congr 1; rw [C0_val, map_prod]; exact Finset.prod_congr rfl fun y' _ => by rw [C0_val]
    have hlag0 : (C0 (lagWt w1 y) : RatFunc K) =
        ((C0 (∏ y' ∈ (Finset.univ : Finset B₁).erase y, (w1 y + w1 y')) : RatFunc K))⁻¹ := by
      rw [C0_val, C0_val, lagWt, map_inv₀, map_prod, map_prod]
      congr 1; exact Finset.prod_congr rfl fun y' _ => by rw [char2_sub_eq_add]
    rw [hsplit, hP1, hP2, mul_inv, mul_inv, mul_inv, inv_inv, inv_inv]
    simp only [lagReg1, Subring.coe_mul, invReg0_val, hlag0]
    have ht_pow : t ^ (s + 2) * t ^ s = t ^ (2 * s + 2) := by rw [← pow_add]; congr 1; omega
    calc _ = (prodF13 y : RatFunc K)⁻¹ * (C0 (∏ y' ∈ Finset.univ.erase y, (w1 y + w1 y')) : RatFunc K)⁻¹ *
          (t ^ (s + 2) * t ^ s) := by ring
      _ = _ := by rw [ht_pow]; ring
  -- Unified entry scaling helper for `∑ p : B₃ ⊕ B₁, g p * lagWt w p * w p ^ d` divided by `t ^ eR`:
  have hentry_reg : ∀ (g : (B₃ ⊕ B₁) → ZMod 2) (d eR : ℕ) (he1 : eR ≤ s + 1) (he2 : d + eR ≤ 2 * s + 2),
      ∃ reg : Reg0 K,
        eval0 reg =
          (if eR = s + 1 then P₁⁻¹ * ∑ x : B₃, tourEntry (K := K) (g (Sum.inl x)) * lagWt w3 x * w3 x ^ d else 0) +
          (if d + eR = 2 * s + 2 then
            ∑ y : B₁, tourEntry (K := K) (g (Sum.inr y)) * lagWt w1 y * (w1 y ^ (s + 2))⁻¹ * w1 y ^ d
          else 0) ∧
        (reg : RatFunc K) = (t ^ eR)⁻¹ * ∑ p : B₃ ⊕ B₁, tourEntry (K := RatFunc K) (g p) * lagWt w p * w p ^ d := by
    intro g d eR he1 he2
    let reg : Reg0 K :=
      eps0 ^ (s + 1 - eR) * (∑ x : B₃, C0 (tourEntry (K := K) (g (Sum.inl x)) * w3 x ^ d) * lagReg3 x) +
      eps0 ^ (2 * s + 2 - d - eR) * (∑ y : B₁, C0 (tourEntry (K := K) (g (Sum.inr y)) * w1 y ^ d) * lagReg1 y)
    refine ⟨reg, ?_, ?_⟩
    · simp only [reg, map_add, map_mul, map_pow, map_sum, eval0_eps0, eval0_C0, hlagReg3_ev, hlagReg1_ev]
      congr 1
      · by_cases h1 : eR = s + 1
        · simp only [h1, Nat.sub_self, pow_zero, one_mul, ↓reduceIte, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        · simp only [h1, ↓reduceIte, zero_pow (by omega : s + 1 - eR ≠ 0), zero_mul]
      · by_cases h2 : d + eR = 2 * s + 2
        · have h0 : 2 * s + 2 - d - eR = 0 := by omega
          simp only [h2, h0, pow_zero, one_mul, ↓reduceIte]
          exact Finset.sum_congr rfl fun y _ => by ring
        · simp only [h2, ↓reduceIte, zero_pow (by omega : 2 * s + 2 - d - eR ≠ 0), zero_mul]
    · rw [Fintype.sum_sum_type, mul_add]
      simp only [reg, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
        ht_eps, hC0_mul, hC0_pow, hteC, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [hlag_inl x]; dsimp only [w]
        have ht1 : (t ^ eR)⁻¹ * t ^ (s + 1) = t ^ (s + 1 - eR) := by rw [mul_comm]; exact ht_sub _ _ he1
        calc _ = (tourEntry (K := RatFunc K) (g (Sum.inl x)) * (C0 (w3 x) : RatFunc K) ^ d * lagReg3 x) *
              t ^ (s + 1 - eR) := by ring
          _ = (tourEntry (K := RatFunc K) (g (Sum.inl x)) * (C0 (w3 x) : RatFunc K) ^ d * lagReg3 x) *
              ((t ^ eR)⁻¹ * t ^ (s + 1)) := by rw [ht1]
          _ = _ := by ring
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [hlag_inr y]; dsimp only [w]; rw [mul_pow, inv_pow]
        have ht2 : (t ^ eR)⁻¹ * t ^ (2 * s + 2) * (t ^ d)⁻¹ = t ^ (2 * s + 2 - d - eR) := by
          have hinv : (t ^ eR)⁻¹ * (t ^ d)⁻¹ = (t ^ (d + eR))⁻¹ := by rw [← mul_inv, ← pow_add, add_comm]
          calc _ = t ^ (2 * s + 2) * ((t ^ eR)⁻¹ * (t ^ d)⁻¹) := by ring
            _ = t ^ (2 * s + 2) * (t ^ (d + eR))⁻¹ := by rw [hinv]
            _ = t ^ (2 * s + 2 - (d + eR)) := ht_sub _ _ he2
            _ = t ^ (2 * s + 2 - d - eR) := by congr 1; omega
        calc _ = (tourEntry (K := RatFunc K) (g (Sum.inr y)) * (C0 (w1 y) : RatFunc K) ^ d * lagReg1 y) *
              t ^ (2 * s + 2 - d - eR) := by ring
          _ = (tourEntry (K := RatFunc K) (g (Sum.inr y)) * (C0 (w1 y) : RatFunc K) ^ d * lagReg1 y) *
              ((t ^ eR)⁻¹ * t ^ (2 * s + 2) * (t ^ d)⁻¹) := by rw [ht2]
          _ = _ := by ring
  -- Define uniform row scaling exponents for `minorD2s` (`2s × 2s`) and `augBorderMat2s` (`(2s + 1) × (2s + 1)`):
  let eD : Fin (2 * s) → ℕ := fun a => if a.1 < s then s + 1 else 2 * s + 1 - a.1
  let E_D : ℕ := ∑ a : Fin (2 * s), eD a
  let eA : Fin (2 * s + 1) → ℕ := fun a => if a.1 ≤ s then s + 1 else 2 * s + 1 - a.1
  let E_A : ℕ := ∑ a : Fin (2 * s + 1), eA a
  refine ⟨w, E_D, E_A, hw_inj, ?_, ?_⟩
  · -- Part 1: `minorD2s w s E = t ^ E_D * D_reg` with `eval0 D_reg = (step4LimitDMat ...).det`!
    intro E
    let M : Matrix (Fin (2 * s)) (Fin (2 * s)) (RatFunc K) :=
      (borderMat2s w s E).submatrix (Fin.last (2 * s)).succAbove id
    have hM_det : minorD2s w s E = M.det := by
      simp only [minorD2s, cramerVec, M]
    have hrow : ∀ (a cm : Fin (2 * s)),
        ∃ r : Reg0 K,
          eval0 r = step4LimitDMat w3 w1 s (fun c x => E c (Sum.inl x)) (fun c y => E c (Sum.inr y)) a cm ∧
          (r : RatFunc K) = (t ^ eD a)⁻¹ * M a cm := by
      intro a cm
      let m := (finProdFinEquiv.symm cm).1
      let c := (finProdFinEquiv.symm cm).2
      have he1 : eD a ≤ s + 1 := by dsimp only [eD]; split_ifs <;> omega
      have he2 : (a.1 + m.1) + eD a ≤ 2 * s + 2 := by
        have hm := m.2; dsimp only [eD]; split_ifs <;> omega
      rcases hentry_reg (E c) (a.1 + m.1) (eD a) he1 he2 with ⟨r, hev, hval⟩
      refine ⟨r, ?_, ?_⟩
      · rw [hev]
        simp only [step4LimitDMat, Matrix.of_apply]
        congr 1
        · by_cases ha : a.1 ≤ s
          · have heq : eD a = s + 1 := by dsimp only [eD]; split_ifs <;> omega
            simp [ha, heq, P₁, m, c]
          · have hne : eD a ≠ s + 1 := by dsimp only [eD]; split_ifs <;> omega
            simp [ha, hne]
        · by_cases hsm : s ≤ a.1 ∧ m.1 = 1
          · have hde : a.1 + m.1 + eD a = 2 * s + 2 := by dsimp only [eD]; split_ifs <;> omega
            simp only [m, c] at hsm hde ⊢
            rw [if_pos hde, if_pos hsm]
            split_ifs with has
            · refine Finset.sum_congr rfl fun y _ => ?_
              have hw_can : (w1 y ^ (s + 2))⁻¹ * w1 y ^ (a.1 + (finProdFinEquiv.symm cm).1.1) = (w1 y)⁻¹ := by
                rw [show a.1 + (finProdFinEquiv.symm cm).1.1 = s + 1 by omega, show s + 2 = (s + 1) + 1 by omega, pow_succ, mul_inv]
                calc _ = (w1 y)⁻¹ * ((w1 y ^ (s + 1))⁻¹ * w1 y ^ (s + 1)) := by ring
                  _ = (w1 y)⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero _ (hw1_ne y)), mul_one]
              calc _ = (tourEntry (K := K) (E (finProdFinEquiv.symm cm).2 (Sum.inr y)) * lagWt w1 y) *
                    ((w1 y ^ (s + 2))⁻¹ * w1 y ^ (a.1 + (finProdFinEquiv.symm cm).1.1)) := by ring
                _ = _ := by rw [hw_can]
            · refine Finset.sum_congr rfl fun y _ => ?_
              have hw_can : (w1 y ^ (s + 2))⁻¹ * w1 y ^ (a.1 + (finProdFinEquiv.symm cm).1.1) = w1 y ^ (a.1 - (s + 1)) := by
                have hsp : w1 y ^ (a.1 + (finProdFinEquiv.symm cm).1.1) = w1 y ^ (s + 2) * w1 y ^ (a.1 - (s + 1)) := by
                  rw [← pow_add]; congr 1; omega
                rw [hsp, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hw1_ne y)), one_mul]
              calc _ = (tourEntry (K := K) (E (finProdFinEquiv.symm cm).2 (Sum.inr y)) * lagWt w1 y) *
                    ((w1 y ^ (s + 2))⁻¹ * w1 y ^ (a.1 + (finProdFinEquiv.symm cm).1.1)) := by ring
                _ = _ := by rw [hw_can]
          · have hne : a.1 + m.1 + eD a ≠ 2 * s + 2 := by
              have hm := m.2; dsimp only [eD]; split_ifs <;> omega
            simp only [m, c] at hsm hne ⊢
            rw [if_neg hne, if_neg hsm]
      · rw [hval]
        simp only [M, Matrix.submatrix_apply, Fin.succAbove_last, id_eq, borderMat2s, Matrix.of_apply,
          Fin.val_castSucc, m, c]
    choose R_reg hR_ev hR_val using hrow
    let R_mat : Matrix (Fin (2 * s)) (Fin (2 * s)) (Reg0 K) := Matrix.of R_reg
    refine ⟨R_mat.det, ?_, ?_⟩
    · rw [RingHom.map_det eval0 R_mat]
      congr 1; ext a cm; exact hR_ev a cm
    · have hmat : (Matrix.diagonal fun a : Fin (2 * s) => (t ^ eD a)⁻¹) * M = R_mat.map (Reg0 K).subtype := by
        ext a cm; rw [Matrix.diagonal_mul]; exact (hR_val a cm).symm
      have hdet_eq := congrArg Matrix.det hmat
      rw [Matrix.det_mul, Matrix.det_diagonal,
        show (R_mat.map (Reg0 K).subtype).det = (Reg0 K).subtype R_mat.det from (RingHom.map_det (Reg0 K).subtype R_mat).symm] at hdet_eq
      have hprod : (∏ a : Fin (2 * s), (t ^ eD a)⁻¹) = (t ^ E_D)⁻¹ := by
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hprod] at hdet_eq
      have hmul := congrArg (t ^ E_D * ·) hdet_eq
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero E_D ht_ne), one_mul] at hmul
      rw [hM_det, hmul]; rfl
  · -- Part 2: `(augBorderMat2s w s E h).det = t ^ E_A * A_reg`!
    intro E h
    let M : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) (RatFunc K) := augBorderMat2s w s E h
    -- Helper: limit entry for `(a, j)`:
    let limA : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) K := Matrix.of fun a j =>
      Fin.lastCases
        (if a.1 ≤ s then P₁⁻¹ * ∑ x : B₃, tourEntry (K := K) (h (Sum.inl x)) * lagWt w3 x * w3 x ^ a.1 else 0)
        (fun cm =>
          let m := (finProdFinEquiv.symm cm).1
          let c := (finProdFinEquiv.symm cm).2
          (if a.1 ≤ s then P₁⁻¹ * ∑ x : B₃, tourEntry (K := K) (E c (Sum.inl x)) * lagWt w3 x * w3 x ^ (a.1 + m.1) else 0) +
          (if s ≤ a.1 ∧ m.1 = 1 then
            if a.1 = s then ∑ y : B₁, tourEntry (K := K) (E c (Sum.inr y)) * lagWt w1 y * (w1 y)⁻¹
            else ∑ y : B₁, tourEntry (K := K) (E c (Sum.inr y)) * lagWt w1 y * w1 y ^ (a.1 - (s + 1))
          else 0))
        j
    have hrow : ∀ (a j : Fin (2 * s + 1)),
        ∃ r : Reg0 K, eval0 r = limA a j ∧ (r : RatFunc K) = (t ^ eA a)⁻¹ * M a j := by
      intro a j
      refine Fin.lastCases ?_ ?_ j
      · have he1 : eA a ≤ s + 1 := by dsimp only [eA]; split_ifs <;> omega
        have he2 : a.1 + eA a ≤ 2 * s + 2 := by dsimp only [eA]; split_ifs <;> omega
        rcases hentry_reg h a.1 (eA a) he1 he2 with ⟨r, hev, hval⟩
        refine ⟨r, ?_, ?_⟩
        · rw [hev]
          have hne2 : a.1 + eA a ≠ 2 * s + 2 := by dsimp only [eA]; split_ifs <;> omega
          simp only [limA, Matrix.of_apply, Fin.lastCases_last, hne2, ↓reduceIte, add_zero]
          by_cases ha : a.1 ≤ s
          · have heq : eA a = s + 1 := by dsimp only [eA]; simp [ha]
            simp [ha, heq, P₁]
          · have hne : eA a ≠ s + 1 := by dsimp only [eA]; split_ifs <;> omega
            simp [ha, hne]
        · rw [hval]; simp only [M, augBorderMat2s, Matrix.of_apply, Fin.lastCases_last]
      · intro cm
        let m := (finProdFinEquiv.symm cm).1
        let c := (finProdFinEquiv.symm cm).2
        have he1 : eA a ≤ s + 1 := by dsimp only [eA]; split_ifs <;> omega
        have he2 : (a.1 + m.1) + eA a ≤ 2 * s + 2 := by
          have hm := m.2; dsimp only [eA]; split_ifs <;> omega
        rcases hentry_reg (E c) (a.1 + m.1) (eA a) he1 he2 with ⟨r, hev, hval⟩
        refine ⟨r, ?_, ?_⟩
        · rw [hev]
          simp only [limA, Matrix.of_apply, Fin.lastCases_castSucc]
          congr 1
          · by_cases ha : a.1 ≤ s
            · have heq : eA a = s + 1 := by dsimp only [eA]; simp [ha]
              simp [ha, heq, P₁, m, c]
            · have hne : eA a ≠ s + 1 := by dsimp only [eA]; split_ifs <;> omega
              simp [ha, hne]
          · by_cases hsm : s ≤ a.1 ∧ m.1 = 1
            · have hde : a.1 + m.1 + eA a = 2 * s + 2 := by dsimp only [eA]; split_ifs <;> omega
              simp only [m, c] at hsm hde ⊢
              rw [if_pos hde, if_pos hsm]
              split_ifs with has
              · refine Finset.sum_congr rfl fun y _ => ?_
                have hw_can : (w1 y ^ (s + 2))⁻¹ * w1 y ^ (a.1 + (finProdFinEquiv.symm cm).1.1) = (w1 y)⁻¹ := by
                  rw [show a.1 + (finProdFinEquiv.symm cm).1.1 = s + 1 by omega, show s + 2 = (s + 1) + 1 by omega, pow_succ, mul_inv]
                  calc _ = (w1 y)⁻¹ * ((w1 y ^ (s + 1))⁻¹ * w1 y ^ (s + 1)) := by ring
                    _ = (w1 y)⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero _ (hw1_ne y)), mul_one]
                calc _ = (tourEntry (K := K) (E (finProdFinEquiv.symm cm).2 (Sum.inr y)) * lagWt w1 y) *
                      ((w1 y ^ (s + 2))⁻¹ * w1 y ^ (a.1 + (finProdFinEquiv.symm cm).1.1)) := by ring
                  _ = _ := by rw [hw_can]
              · refine Finset.sum_congr rfl fun y _ => ?_
                have hw_can : (w1 y ^ (s + 2))⁻¹ * w1 y ^ (a.1 + (finProdFinEquiv.symm cm).1.1) = w1 y ^ (a.1 - (s + 1)) := by
                  have hsp : w1 y ^ (a.1 + (finProdFinEquiv.symm cm).1.1) = w1 y ^ (s + 2) * w1 y ^ (a.1 - (s + 1)) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hsp, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hw1_ne y)), one_mul]
                calc _ = (tourEntry (K := K) (E (finProdFinEquiv.symm cm).2 (Sum.inr y)) * lagWt w1 y) *
                      ((w1 y ^ (s + 2))⁻¹ * w1 y ^ (a.1 + (finProdFinEquiv.symm cm).1.1)) := by ring
                  _ = _ := by rw [hw_can]
            · have hne : a.1 + m.1 + eA a ≠ 2 * s + 2 := by
                have hm := m.2; dsimp only [eA]; split_ifs <;> omega
              simp only [m, c] at hsm hne ⊢
              rw [if_neg hne, if_neg hsm]
        · rw [hval]; simp only [M, augBorderMat2s, Matrix.of_apply, Fin.lastCases_castSucc, borderMat2s, m, c]
    choose R_reg hR_ev hR_val using hrow
    let R_mat : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) (Reg0 K) := Matrix.of R_reg
    -- Compute `limA.det` by block upper-triangular reindexing `(Fin (s + 1) ⊕ Fin s) ≃ Fin (2 * s + 1)`!
    let eRow : (Fin (s + 1) ⊕ Fin s) ≃ Fin (2 * s + 1) :=
      finSumFinEquiv.trans (finCongr (by omega))
    let eCol : (Fin (s + 1) ⊕ Fin s) ≃ Fin (2 * s + 1) :=
      { toFun := fun
          | Sum.inl k => Fin.lastCases (Fin.last (2 * s)) (fun c => (finProdFinEquiv (0, c)).castSucc) k
          | Sum.inr c => (finProdFinEquiv (1, c)).castSucc
        invFun := fun j =>
          Fin.lastCases (Sum.inl (Fin.last s))
            (fun cm =>
              let m := (finProdFinEquiv.symm cm).1
              let c := (finProdFinEquiv.symm cm).2
              if m = 0 then Sum.inl c.castSucc else Sum.inr c) j
        left_inv := fun
          | Sum.inl k => by
            refine Fin.lastCases ?_ ?_ k
            · simp only [Fin.lastCases_last]
            · intro c
              simp only [Fin.lastCases_castSucc, Equiv.symm_apply_apply, ↓reduceIte]
          | Sum.inr c => by
            simp only [Fin.lastCases_castSucc, Equiv.symm_apply_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        right_inv := fun j => by
          refine Fin.lastCases ?_ ?_ j
          · simp only [Fin.lastCases_last]
          · intro cm
            have hm : (finProdFinEquiv.symm cm).1 = 0 ∨ (finProdFinEquiv.symm cm).1 = 1 := by
              have hv : (finProdFinEquiv.symm cm).1.1 = 0 ∨ (finProdFinEquiv.symm cm).1.1 = 1 := by omega
              rcases hv with h0 | h1
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr (Fin.ext h1)
            rcases hm with h0 | h1
            · simp only [Fin.lastCases_castSucc, h0, ↓reduceIte]
              congr 1; rw [← h0, Prod.mk.eta, Equiv.apply_symm_apply]
            · simp only [Fin.lastCases_castSucc, h1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
              congr 1; rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply] }
    have hlim_det : limA.det = P₁⁻¹ ^ (s + 1) *
        (hankelBorderMat w3 (s + 1) (Fin.lastCases (fun x => h (Sum.inl x)) (fun c x => E c (Sum.inl x)))).det *
        (hankelBorderMat w1 s (fun c y => E c (Sum.inr y))).det := by
      have hreidx : limA.reindex eRow.symm eCol.symm =
          Matrix.fromBlocks
            (P₁⁻¹ • hankelBorderMat w3 (s + 1) (Fin.lastCases (fun x => h (Sum.inl x)) (fun c x => E c (Sum.inl x))))
            (Matrix.of fun r c => limA (eRow (Sum.inl r)) (eCol (Sum.inr c)))
            0
            (hankelBorderMat w1 s (fun c y => E c (Sum.inr y))) := by
        ext x y
        rcases x with r | r <;> rcases y with c | c
        · -- Top-left `(s + 1) × (s + 1)`:
          have hr : (eRow (Sum.inl r)).1 = r.1 := by simp [eRow]
          have hr_le : r.1 ≤ s := by omega
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁,
            Matrix.smul_apply, smul_eq_mul, hankelBorderMat, Matrix.of_apply]
          refine Fin.lastCases ?_ ?_ c
          · simp only [eCol, Equiv.coe_fn_mk, limA, Matrix.of_apply, Fin.lastCases_last, hr, hr_le, ↓reduceIte]
          · intro c'
            have hnot1 : ¬ (s ≤ r.1 ∧ (0 : ℕ) = 1) := fun h => absurd h.2 (by decide)
            simp only [eCol, Equiv.coe_fn_mk, limA, Matrix.of_apply, Fin.lastCases_castSucc, Equiv.symm_apply_apply,
              hr, hr_le, Fin.val_zero, ↓reduceIte, hnot1, add_zero]
        · rfl
        · -- Bottom-left `s × (s + 1)` = 0:
          have hr : (eRow (Sum.inr r)).1 = s + 1 + r.1 := by simp [eRow]
          have hr_gt : ¬ (eRow (Sum.inr r)).1 ≤ s := by rw [hr]; omega
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply]
          refine Fin.lastCases ?_ ?_ c
          · simp only [eCol, Equiv.coe_fn_mk, limA, Matrix.of_apply, Fin.lastCases_last, hr_gt, ↓reduceIte]
          · intro c'
            have hnot1 : ¬ (s ≤ (eRow (Sum.inr r)).1 ∧ (0 : Fin 2).1 = 1) := fun h => absurd h.2 (by decide)
            simp only [eCol, Equiv.coe_fn_mk, limA, Matrix.of_apply, Fin.lastCases_castSucc, Equiv.symm_apply_apply,
              hr_gt, ↓reduceIte, hnot1, add_zero]
        · -- Bottom-right `s × s` = `hankelBorderMat w1 s`:
          have hr : (eRow (Sum.inr r)).1 = s + 1 + r.1 := by simp [eRow]
          have hr_gt : ¬ (eRow (Sum.inr r)).1 ≤ s := by rw [hr]; omega
          have hr_ge : s ≤ (eRow (Sum.inr r)).1 := by rw [hr]; omega
          have hr_ne : (eRow (Sum.inr r)).1 ≠ s := by rw [hr]; omega
          have hr_sub : (eRow (Sum.inr r)).1 - (s + 1) = r.1 := by rw [hr]; omega
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₂,
            eCol, Equiv.coe_fn_mk, limA, hankelBorderMat, Matrix.of_apply, Fin.lastCases_castSucc,
            Equiv.symm_apply_apply, hr_gt, hr_ge, show (1 : Fin 2).1 = 1 from rfl, and_self,
            hr_ne, hr_sub, ↓reduceIte, zero_add]
      -- In char 2, `det (limA.reindex eRow.symm eCol.symm) = limA.det`!
      have hdet_eq : (limA.reindex eRow.symm eCol.symm).det = limA.det := by
        let σ : Equiv.Perm (Fin (2 * s + 1)) := eRow.symm.trans eCol
        have hperm : limA.reindex eRow.symm eCol.symm = (limA.submatrix id σ).reindex eRow.symm eRow.symm := by
          ext x y; simp [Matrix.reindex_apply, Matrix.submatrix_apply, σ]
        rw [hperm, Matrix.det_reindex_self]
        have hsub_t : limA.submatrix id σ = (limAᵀ.submatrix σ id)ᵀ := by ext i j; rfl
        rw [hsub_t, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
        have hsign : (Equiv.Perm.sign σ : K) = 1 := by
          have hneg : (-1 : K) = 1 := by rw [neg_eq_iff_add_eq_zero, char2_add_self]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
          · simp
          · simp [hneg]
        rw [hsign, one_mul]
      rw [← hdet_eq, hreidx, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_fin, mul_assoc]
    refine ⟨R_mat.det, ?_, ?_⟩
    · rw [RingHom.map_det eval0 R_mat]
      have hmap : R_mat.map eval0 = limA := by ext a j; exact hR_ev a j
      change (R_mat.map eval0).det = _
      rw [hmap, hlim_det]
    · have hmat : (Matrix.diagonal fun a : Fin (2 * s + 1) => (t ^ eA a)⁻¹) * M = R_mat.map (Reg0 K).subtype := by
        ext a j; rw [Matrix.diagonal_mul]; exact (hR_val a j).symm
      have hdet_eq := congrArg Matrix.det hmat
      rw [Matrix.det_mul, Matrix.det_diagonal,
        show (R_mat.map (Reg0 K).subtype).det = (Reg0 K).subtype R_mat.det from (RingHom.map_det (Reg0 K).subtype R_mat).symm] at hdet_eq
      have hprod : (∏ a : Fin (2 * s + 1), (t ^ eA a)⁻¹) = (t ^ E_A)⁻¹ := by
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hprod] at hdet_eq
      have hmul := congrArg (t ^ E_A * ·) hdet_eq
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero E_A ht_ne), one_mul] at hmul
      exact hmul

end Step4Scaling

/-! ### Section 3: Step 5 — Sending `w3 x_* = ζ⁻¹ → ∞` in `B₃` -/

section Step5ZetaLimit

/-- **Step 5 Master Limit (`step5_zeta_infty`):**
Given `|B₃| = s + 2`, `|B₁| = s + 1`, `x_* : B₃`, `B₃' := {x : B₃ // x ≠ x_*}`, injective
`w3' : B₃' → K`, and injective `w1 : B₁ → K` (`∀ y, w1 y ≠ 0`):
Specializing `w3 x_* = ζ⁻¹`, `w3 x = C0 (w3' x)` (`x : B₃'`) and `w1_ext y = C0 (w1 y)` in `RatFunc K`:
1. For EVERY `E3 : Fin s → B₃ → ZMod 2` and `E1 : Fin s → B₁ → ZMod 2`:
   `(step4LimitDMat w3 w1_ext s E3 E1).det = ζ ^ s * D5_reg` with
   `eval0 D5_reg = (∏ y, w1 y)⁻¹ ^ s * (hankelBorderMat w3' s (fun c x => E3 c x.1)).det * (shiftedBRMat w1 s E1 (fun c => E3 c x_*)).det`!
2. For EVERY `eB₃ : Fin (s + 2) ≃ B₃`, `eB3' : Fin (s + 1) ≃ B₃'`, and `E3, h3`:
   `(hankelBorderMat w3 (s + 1) (Fin.lastCases h3 E3)).det = ζ ^ (s + 1) * V_reg * tourEntry (augF2Mat eB₃ (Fin.lastCases h3 E3)).det`
   with `eval0 V_reg = (Matrix.vandermonde (w3' ∘ eB3')).det⁻¹`! -/
lemma step5_zeta_infty {B₃ B₁ K : Type*} [Fintype B₃] [DecidableEq B₃] [Fintype B₁] [DecidableEq B₁]
    [Field K] [CharP K 2] {s : ℕ} (hs : 1 ≤ s)
    (hB3 : Fintype.card B₃ = s + 2)
    (xstar : B₃)
    (eB₃ : Fin (s + 2) ≃ B₃) (eB3' : Fin (s + 1) ≃ {x : B₃ // x ≠ xstar})
    (w3' : {x : B₃ // x ≠ xstar} → K) (hw3' : Function.Injective w3')
    (w1 : B₁ → K) (hw1 : Function.Injective w1) (hw1_ne : ∀ y : B₁, w1 y ≠ 0) :
    ∃ (w3 : B₃ → RatFunc K) (V_reg : Reg0 K),
      Function.Injective w3 ∧
      eval0 V_reg = (Matrix.vandermonde (w3' ∘ eB3')).det⁻¹ ∧
      (∀ (E3 : Fin s → B₃ → ZMod 2) (E1 : Fin s → B₁ → ZMod 2),
        ∃ D5_reg : Reg0 K,
          eval0 D5_reg = (∏ y : B₁, w1 y)⁻¹ ^ s *
            (hankelBorderMat w3' s (fun c x => E3 c x.1)).det *
            (shiftedBRMat w1 s E1 (fun c => E3 c xstar)).det ∧
          (step4LimitDMat w3 (fun y => C0 (w1 y)) s E3 E1).det =
            (RatFunc.X : RatFunc K) ^ s * (D5_reg : RatFunc K)) ∧
      (∀ (E3 : Fin s → B₃ → ZMod 2) (h3 : B₃ → ZMod 2),
        (hankelBorderMat w3 (s + 1) (Fin.lastCases h3 E3)).det =
          (RatFunc.X : RatFunc K) ^ (s + 1) * (V_reg : RatFunc K) *
            tourEntry (K := RatFunc K) (augF2Mat eB₃ (Fin.lastCases h3 E3)).det) := by
  let B₃' := {x : B₃ // x ≠ xstar}
  have hcard3' : Fintype.card B₃' = s + 1 := by
    rw [Fintype.card_congr eB3'.symm, Fintype.card_fin]
  let ζ : RatFunc K := RatFunc.X
  have hζ_eps : (eps0 (K := K) : RatFunc K) = ζ := eps0_val
  have hζ_ne : ζ ≠ 0 := by rw [← hζ_eps]; exact eps0_ne_zero
  let w3 : B₃ → RatFunc K := fun x => if hx : x = xstar then ζ⁻¹ else C0 (w3' ⟨x, hx⟩)
  have hw3_x : w3 xstar = ζ⁻¹ := by simp [w3]
  have hw3_B3' : ∀ x : B₃', w3 x.1 = C0 (w3' x) := fun x => by simp [w3, x.2]
  have hw3_inj : Function.Injective w3 := by
    intro a b hab
    by_cases ha : a = xstar <;> by_cases hb : b = xstar
    · rw [ha, hb]
    · rw [ha, hw3_x, hw3_B3' ⟨b, hb⟩] at hab
      have h1 : (eps0 * C0 (w3' ⟨b, hb⟩) : Reg0 K) = 1 :=
        Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one, hζ_eps, ← hab, mul_inv_cancel₀ hζ_ne])
      have := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_eps0, zero_mul] at this
      exact absurd this zero_ne_one
    · rw [hb, hw3_x, hw3_B3' ⟨a, ha⟩] at hab
      have h1 : (eps0 * C0 (w3' ⟨a, ha⟩) : Reg0 K) = 1 :=
        Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one, hζ_eps, hab, mul_inv_cancel₀ hζ_ne])
      have := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_eps0, zero_mul] at this
      exact absurd this zero_ne_one
    · rw [hw3_B3' ⟨a, ha⟩, hw3_B3' ⟨b, hb⟩] at hab
      have hev := congrArg eval0 (Subtype.ext hab : C0 (w3' ⟨a, ha⟩) = C0 (w3' ⟨b, hb⟩))
      simp only [eval0_C0] at hev; exact congrArg Subtype.val (hw3' hev)
  have hteC : ∀ z : ZMod 2, (C0 (tourEntry (K := K) z) : RatFunc K) = tourEntry (K := RatFunc K) z := fun z => by
    rw [C0_val, tourEntry_map]
  have hC0_mul : ∀ a b : K, (C0 (a * b) : RatFunc K) = C0 a * C0 b := fun a b => by
    rw [C0_val, C0_val, C0_val, map_mul]
  have hC0_add : ∀ a b : K, (C0 (a + b) : RatFunc K) = C0 a + C0 b := fun a b => by
    rw [C0_val, C0_val, C0_val, map_add]
  have hC0_pow : ∀ (a : K) (k : ℕ), (C0 (a ^ k) : RatFunc K) = (C0 a : RatFunc K) ^ k := fun a k => by
    rw [C0_val, C0_val, map_pow]
  have hζ_sub : ∀ a b : ℕ, b ≤ a → ζ ^ a * (ζ ^ b)⁻¹ = ζ ^ (a - b) := fun a b hba => by
    have hsp : ζ ^ a = ζ ^ (a - b) * ζ ^ b := by rw [← pow_add]; congr 1; omega
    rw [hsp, mul_assoc, mul_inv_cancel₀ (pow_ne_zero b hζ_ne), mul_one]
  -- Exact `lagWt w3` on `B₃'` (`O(ζ)`) and `xstar` (`O(ζ^{s + 1})`):
  let f3 : B₃' → Reg0 K := fun x => 1 + eps0 * C0 (w3' x)
  have hf3_ev : ∀ x : B₃', eval0 (f3 x) = 1 := fun x => by
    simp only [f3, map_add, map_one, map_mul, eval0_eps0, eval0_C0, zero_mul, add_zero]
  have hf3_ne : ∀ x : B₃', eval0 (f3 x) ≠ 0 := fun x => by rw [hf3_ev]; exact one_ne_zero
  have hx_xs : ∀ x : B₃', w3 x.1 + w3 xstar = (f3 x : RatFunc K) * ζ⁻¹ := fun x => by
    rw [hw3_B3' x, hw3_x]; simp only [f3, Subring.coe_add, Subring.coe_one, Subring.coe_mul, hζ_eps]
    calc (C0 (w3' x) : RatFunc K) + ζ⁻¹ = (C0 (w3' x) : RatFunc K) * (ζ * ζ⁻¹) + ζ⁻¹ := by rw [mul_inv_cancel₀ hζ_ne, mul_one]
      _ = _ := by ring
  let lagReg3 : B₃' → Reg0 K := fun x => C0 (lagWt w3' x) * invReg0 (f3 x) (hf3_ne x)
  have hlagReg3_ev : ∀ x : B₃', eval0 (lagReg3 x) = lagWt w3' x := fun x => by
    simp only [lagReg3, map_mul, eval0_C0, eval0_invReg0, hf3_ev, inv_one, mul_one]
  have hlag3_B3' : ∀ x : B₃', lagWt w3 x.1 = (lagReg3 x : RatFunc K) * ζ := fun x => by
    unfold lagWt
    have hx_mem : xstar ∈ (Finset.univ : Finset B₃).erase x.1 := Finset.mem_erase.mpr ⟨x.2.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hx_mem]; simp_rw [char2_sub_eq_add]
    have hprod : (∏ r ∈ ((Finset.univ : Finset B₃).erase x.1).erase xstar, (w3 x.1 + w3 r)) =
        (C0 (∏ q ∈ (Finset.univ : Finset B₃').erase x, (w3' x + w3' q)) : RatFunc K) := by
      rw [C0_val, map_prod]
      refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
        (fun r hr => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun q hq => ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
        (fun r hr => by rw [hw3_B3' x, hw3_B3' ⟨r, (Finset.mem_erase.mp hr).1⟩, C0_val, C0_val, map_add])
    have hlag0 : (C0 (lagWt w3' x) : RatFunc K) =
        ((C0 (∏ q ∈ (Finset.univ : Finset B₃').erase x, (w3' x + w3' q)) : RatFunc K))⁻¹ := by
      rw [C0_val, C0_val, lagWt, map_inv₀, map_prod, map_prod]
      congr 1; exact Finset.prod_congr rfl fun q _ => by rw [char2_sub_eq_add]
    rw [hprod, hx_xs x, mul_inv, mul_inv, inv_inv]
    simp only [lagReg3, Subring.coe_mul, invReg0_val, hlag0]; ring
  let prodF3 : Reg0 K := ∏ x : B₃', f3 x
  have hprodF3_ev : eval0 prodF3 = 1 := by simp only [prodF3, map_prod, hf3_ev, Finset.prod_const_one]
  let lagRegV : Reg0 K := invReg0 prodF3 (by rw [hprodF3_ev]; exact one_ne_zero)
  have hlagRegV_ev : eval0 lagRegV = 1 := by simp only [lagRegV, eval0_invReg0, hprodF3_ev, inv_one]
  have hlag3_xs : lagWt w3 xstar = (lagRegV : RatFunc K) * ζ ^ (s + 1) := by
    unfold lagWt; simp_rw [char2_sub_eq_add]
    have hprod : (∏ r ∈ (Finset.univ : Finset B₃).erase xstar, (w3 xstar + w3 r)) =
        (prodF3 : RatFunc K) * (ζ ^ (s + 1))⁻¹ := by
      have hbij : (∏ r ∈ (Finset.univ : Finset B₃).erase xstar, (w3 xstar + w3 r)) =
          ∏ x : B₃', ((f3 x : RatFunc K) * ζ⁻¹) :=
        Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
          (fun r hr => by rw [add_comm]; exact hx_xs ⟨r, (Finset.mem_erase.mp hr).1⟩)
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard3', inv_pow]
      simp only [prodF3, SubmonoidClass.coe_finsetProd]
    rw [hprod, mul_inv, inv_inv]; simp only [lagRegV, invReg0_val]
  -- Exact Vandermonde inverse `(Matrix.vandermonde (w3 ∘ eB₃)).det⁻¹ = ζ ^ (s + 1) * V_reg`!
  let V_reg : Reg0 K := C0 (Matrix.vandermonde (w3' ∘ eB3')).det⁻¹ * lagRegV
  have hV_ev : eval0 V_reg = (Matrix.vandermonde (w3' ∘ eB3')).det⁻¹ := by
    simp only [V_reg, map_mul, eval0_C0, hlagRegV_ev, mul_one]
  have hV_val : (Matrix.vandermonde (w3 ∘ eB₃)).det⁻¹ = ζ ^ (s + 1) * (V_reg : RatFunc K) := by
    -- In char 2, `det (vandermonde (w3 ∘ eB₃))` is independent of the ordering `eB₃`, so re-order `eB₃` to put `xstar` last!
    let eOrd : Fin (s + 2) ≃ B₃ :=
      { toFun := Fin.lastCases xstar (fun k => (eB3' k).1)
        invFun := fun x => if hx : x = xstar then Fin.last (s + 1) else (eB3'.symm ⟨x, hx⟩).castSucc
        left_inv := fun k => by
          refine Fin.lastCases ?_ ?_ k
          · simp
          · intro j; simp [(eB3' j).2]
        right_inv := fun x => by
          by_cases hx : x = xstar
          · simp [hx]
          · simp [hx] }
    have hvand_eq : (Matrix.vandermonde (w3 ∘ eB₃)).det = (Matrix.vandermonde (w3 ∘ eOrd)).det := by
      let σ : Equiv.Perm (Fin (s + 2)) := eB₃.trans eOrd.symm
      have hsub : Matrix.vandermonde (w3 ∘ eB₃) = (Matrix.vandermonde (w3 ∘ eOrd)).submatrix σ id := by
        ext i j; simp [Matrix.vandermonde, Matrix.submatrix_apply, σ]
      rw [hsub, Matrix.det_permute]
      have hsign : (Equiv.Perm.sign σ : RatFunc K) = 1 := by
        have hneg : (-1 : RatFunc K) = 1 := by rw [neg_eq_iff_add_eq_zero, char2_add_self]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
        · simp
        · simp [hneg]
      rw [hsign, one_mul]
    rw [hvand_eq, Matrix.det_vandermonde]
    simp_rw [Function.comp_apply, char2_sub_eq_add]
    -- Split `∏ i : Fin (s + 2), ∏ j ∈ Ioi i, ...` into `i < last` (`j < last` and `j = last`) and `i = last` (empty)!
    rw [Fin.prod_univ_castSucc]
    have hlast_empty : (∏ j ∈ Finset.Ioi (Fin.last (s + 1)), (w3 (eOrd j) + w3 (eOrd (Fin.last (s + 1))))) = 1 := by
      have : Finset.Ioi (Fin.last (s + 1)) = ∅ := by ext j; simp [Fin.le_last]
      rw [this, Finset.prod_empty]
    rw [hlast_empty, mul_one]
    have hinner : ∀ i : Fin (s + 1),
        (∏ j ∈ Finset.Ioi i.castSucc, (w3 (eOrd j) + w3 (eOrd i.castSucc))) =
        ((f3 (eB3' i) : RatFunc K) * ζ⁻¹) *
        (∏ j ∈ Finset.Ioi i, (w3 (eOrd j.castSucc) + w3 (eOrd i.castSucc))) := fun i => by
      have hmem : Fin.last (s + 1) ∈ Finset.Ioi i.castSucc := Finset.mem_Ioi.mpr (Fin.castSucc_lt_last i)
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      · simp only [eOrd, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [add_comm]; exact hx_xs (eB3' i)
      · refine Finset.prod_bij (fun j hj => j.castPred (Finset.mem_erase.mp hj).1)
          (fun j hj => by
            rw [Finset.mem_Ioi]
            have hlt := Finset.mem_Ioi.mp (Finset.mem_erase.mp hj).2
            exact Fin.lt_iff_val_lt_val.mpr (by simpa using Fin.lt_iff_val_lt_val.mp hlt))
          (fun j₁ h1 j₂ h2 heq => by
            have := congrArg Fin.castSucc heq
            simpa [Fin.castSucc_castPred] using this)
          (fun k hk => ⟨k.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last k,
            Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Ioi.mp hk))⟩, by simp⟩)
          (fun j hj => by simp [Fin.castSucc_castPred])
    simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    have hprod_f3 : (∏ i : Fin (s + 1), (f3 (eB3' i) : RatFunc K)) = (prodF3 : RatFunc K) := by
      simp only [prodF3, SubmonoidClass.coe_finsetProd]
      exact eB3'.prod_comp (fun x => (f3 x : RatFunc K))
    have hprod_V' : (∏ i : Fin (s + 1), ∏ j ∈ Finset.Ioi i, (w3 (eOrd j.castSucc) + w3 (eOrd i.castSucc))) =
        (C0 (∏ i : Fin (s + 1), ∏ j ∈ Finset.Ioi i, (w3' (eB3' j) + w3' (eB3' i))) : RatFunc K) := by
      rw [C0_val, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [eOrd, Equiv.coe_fn_mk, Fin.lastCases_castSucc, hw3_B3', C0_val, map_add]
    rw [hprod_f3, hprod_V', mul_inv, mul_inv, inv_inv]
    simp only [V_reg, lagRegV, Subring.coe_mul, invReg0_val, Matrix.det_vandermonde, Function.comp_apply]
    simp_rw [char2_sub_eq_add]
    rw [show (C0 (∏ i : Fin (s + 1), ∏ j ∈ Finset.Ioi i, (w3' (eB3' j) + w3' (eB3' i)))⁻¹ : RatFunc K) =
      (C0 (∏ i : Fin (s + 1), ∏ j ∈ Finset.Ioi i, (w3' (eB3' j) + w3' (eB3' i))) : RatFunc K)⁻¹ by
      rw [C0_val, C0_val, map_inv₀]]
    ring
  -- Now prove both parts!
  let P₁ : K := ∏ y : B₁, w1 y
  have hP₁_ne : P₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => hw1_ne y
  have hP₁_C0 : (∏ y : B₁, (C0 (w1 y) : RatFunc K)) = C0 P₁ := by
    rw [C0_val, map_prod]; exact Finset.prod_congr rfl fun y _ => (C0_val (w1 y)).symm
  have hlag_w1_alg : ∀ y : B₁, lagWt (fun z : B₁ => algebraMap K (RatFunc K) (w1 z)) y = algebraMap K (RatFunc K) (lagWt w1 y) := fun y => by
    unfold lagWt; rw [map_inv₀, map_prod]
    congr 1; exact Finset.prod_congr rfl fun z _ => by dsimp only; rw [map_sub]
  refine ⟨w3, V_reg, hw3_inj, hV_ev, ?_, ?_⟩
  · -- Part 1: `(step4LimitDMat w3 (C0 ∘ w1) s E3 E1).det = ζ ^ s * D5_reg`!
    intro E3 E1
    let M := step4LimitDMat w3 (fun y => (C0 (w1 y) : RatFunc K)) s E3 E1
    let eR : Fin (2 * s) → ℕ := fun a => if a.1 < s then 1 else 0
    -- Compute the limit matrix `limD` directly:
    let limD : Matrix (Fin (2 * s)) (Fin (2 * s)) K := Matrix.of fun a cm =>
      let m := (finProdFinEquiv.symm cm).1
      let c := (finProdFinEquiv.symm cm).2
      if a.1 < s then
        P₁⁻¹ * (∑ x : B₃', tourEntry (K := K) (E3 c x.1) * lagWt w3' x * w3' x ^ (a.1 + m.1)) +
        (if a.1 + m.1 = s then P₁⁻¹ * tourEntry (K := K) (E3 c xstar) else 0)
      else if m.1 = 1 then
        if a.1 = s then
          P₁⁻¹ * tourEntry (K := K) (E3 c xstar) +
          ∑ y : B₁, tourEntry (K := K) (E1 c y) * lagWt w1 y * (w1 y)⁻¹
        else
          ∑ y : B₁, tourEntry (K := K) (E1 c y) * lagWt w1 y * w1 y ^ (a.1 - (s + 1))
      else 0
    have hrow : ∀ a cm : Fin (2 * s),
        ∃ r : Reg0 K, eval0 r = limD a cm ∧ (r : RatFunc K) = (ζ ^ eR a)⁻¹ * M a cm := by
      intro a cm
      let m := (finProdFinEquiv.symm cm).1
      let c := (finProdFinEquiv.symm cm).2
      have hm_lt : m.1 ≤ 1 := by omega
      -- Helper for splitting `P₁⁻¹ * ∑ x : B₃, E3 c x * lagWt w3 x * w3 x ^ d`:
      have hB3_sum : ∀ (d k : ℕ) (hk : k ≤ 1) (hd : d + k ≤ s + 1),
          ∃ r3 : Reg0 K,
            eval0 r3 =
              (if k = 1 then P₁⁻¹ * ∑ x : B₃', tourEntry (K := K) (E3 c x.1) * lagWt w3' x * w3' x ^ d else 0) +
              (if d + k = s + 1 then P₁⁻¹ * tourEntry (K := K) (E3 c xstar) else 0) ∧
            (r3 : RatFunc K) = (ζ ^ k)⁻¹ * ((∏ y : B₁, (C0 (w1 y) : RatFunc K))⁻¹ *
              ∑ x : B₃, tourEntry (K := RatFunc K) (E3 c x) * lagWt w3 x * w3 x ^ d) := fun d k hk hd => by
        let r3 : Reg0 K :=
          eps0 ^ (1 - k) * C0 P₁⁻¹ * (∑ x : B₃', C0 (tourEntry (K := K) (E3 c x.1) * w3' x ^ d) * lagReg3 x) +
          eps0 ^ (s + 1 - d - k) * C0 (P₁⁻¹ * tourEntry (K := K) (E3 c xstar)) * lagRegV
        refine ⟨r3, ?_, ?_⟩
        · simp only [r3, map_add, map_mul, map_pow, map_sum, eval0_eps0, eval0_C0, hlagReg3_ev, hlagRegV_ev, mul_one]
          congr 1
          · by_cases hk1 : k = 1
            · simp only [hk1, Nat.sub_self, pow_zero, one_mul, ↓reduceIte, Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by ring
            · simp only [hk1, ↓reduceIte, zero_pow (by omega : 1 - k ≠ 0), zero_mul]
          · by_cases hdk : d + k = s + 1
            · simp only [hdk, show s + 1 - d - k = 0 by omega, pow_zero, one_mul, ↓reduceIte]
            · simp only [hdk, ↓reduceIte, zero_pow (by omega : s + 1 - d - k ≠ 0), zero_mul]
        · rw [hP₁_C0, sum_split_a xstar]
          simp only [r3, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
            hζ_eps, hC0_mul, hC0_pow, hteC, Finset.mul_sum]
          rw [show (C0 P₁⁻¹ : RatFunc K) = (C0 P₁ : RatFunc K)⁻¹ by rw [C0_val, C0_val, map_inv₀]]
          rw [mul_add, mul_add]
          conv_rhs => rw [add_comm]
          congr 1
          · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [hlag3_B3' x, hw3_B3' x]
            have hζ1 : (ζ ^ k)⁻¹ * ζ = ζ ^ (1 - k) := by rw [mul_comm]; simpa only [pow_one] using hζ_sub 1 k hk
            calc _ = ((C0 P₁ : RatFunc K)⁻¹ * tourEntry (K := RatFunc K) (E3 c x.1) *
                  (C0 (w3' x) : RatFunc K) ^ d * lagReg3 x) * ζ ^ (1 - k) := by ring
              _ = ((C0 P₁ : RatFunc K)⁻¹ * tourEntry (K := RatFunc K) (E3 c x.1) *
                  (C0 (w3' x) : RatFunc K) ^ d * lagReg3 x) * ((ζ ^ k)⁻¹ * ζ) := by rw [hζ1]
              _ = _ := by ring
          · rw [hlag3_xs, hw3_x, inv_pow]
            have hζ2 : (ζ ^ k)⁻¹ * ζ ^ (s + 1) * (ζ ^ d)⁻¹ = ζ ^ (s + 1 - d - k) := by
              have hinv : (ζ ^ k)⁻¹ * (ζ ^ d)⁻¹ = (ζ ^ (d + k))⁻¹ := by rw [← mul_inv, ← pow_add, add_comm]
              calc _ = ζ ^ (s + 1) * ((ζ ^ k)⁻¹ * (ζ ^ d)⁻¹) := by ring
                _ = ζ ^ (s + 1) * (ζ ^ (d + k))⁻¹ := by rw [hinv]
                _ = ζ ^ (s + 1 - (d + k)) := hζ_sub _ _ hd
                _ = ζ ^ (s + 1 - d - k) := by congr 1; omega
            calc _ = ((C0 P₁ : RatFunc K)⁻¹ * tourEntry (K := RatFunc K) (E3 c xstar) * lagRegV) *
                  ζ ^ (s + 1 - d - k) := by ring
              _ = ((C0 P₁ : RatFunc K)⁻¹ * tourEntry (K := RatFunc K) (E3 c xstar) * lagRegV) *
                  ((ζ ^ k)⁻¹ * ζ ^ (s + 1) * (ζ ^ d)⁻¹) := by rw [hζ2]
              _ = _ := by ring
      by_cases ha_lt : a.1 < s
      · have he1 : eR a = 1 := by simp [eR, ha_lt]
        have hnot_ge : ¬ (s ≤ a.1 ∧ m.1 = 1) := by omega
        rcases hB3_sum (a.1 + m.1) 1 (le_refl 1) (by omega) with ⟨r3, hr3_ev, hr3_val⟩
        refine ⟨r3, ?_, ?_⟩
        · rw [hr3_ev]
          simp only [limD, Matrix.of_apply, ha_lt, ↓reduceIte, m, c]
          congr 1; by_cases hsm : a.1 + m.1 = s
          · simp [hsm]
          · simp [hsm, show a.1 + m.1 + 1 ≠ s + 1 by omega]
        · rw [he1, hr3_val]
          simp only [M, step4LimitDMat, Matrix.of_apply, show a.1 ≤ s by omega, ↓reduceIte, hnot_ge, add_zero, m, c]
      · have he0 : eR a = 0 := by simp [eR, ha_lt]
        by_cases has : a.1 = s
        · rcases hB3_sum (a.1 + m.1) 0 (by omega) (by omega) with ⟨r3, hr3_ev, hr3_val⟩
          by_cases hm1 : m.1 = 1
          · let r1 : Reg0 K := C0 (∑ y : B₁, tourEntry (K := K) (E1 c y) * lagWt w1 y * (w1 y)⁻¹)
            refine ⟨r3 + r1, ?_, ?_⟩
            · rw [map_add, hr3_ev]
              have hsum_eq : a.1 + m.1 + 0 = s + 1 := by omega
              rw [if_neg (by decide : (0 : ℕ) ≠ 1), if_pos hsum_eq, zero_add]
              simp only [r1, eval0_C0, limD, Matrix.of_apply, hm1, has, lt_irrefl, ↓reduceIte, m, c]
            · rw [he0, pow_zero, inv_one, one_mul]
              simp only [Subring.coe_add, hr3_val, pow_zero, inv_one, one_mul, M, step4LimitDMat, Matrix.of_apply,
                show s ≤ a.1 ∧ m.1 = 1 from ⟨by omega, hm1⟩, has, ↓reduceIte, m, c]
              congr 1
              · rw [if_pos (le_refl s)]
              · rw [if_pos ⟨le_refl s, trivial⟩]
                simp only [r1, C0_val, map_sum, map_mul, map_inv₀, tourEntry_map]
                exact Finset.sum_congr rfl fun y _ => by rw [hlag_w1_alg y]
          · refine ⟨r3, ?_, ?_⟩
            · rw [hr3_ev]
              have hne_s1 : a.1 + m.1 + 0 ≠ s + 1 := by omega
              rw [if_neg (by decide : (0 : ℕ) ≠ 1), if_neg hne_s1, add_zero]
              simp only [limD, Matrix.of_apply, ha_lt, hm1, ↓reduceIte, m, c]
            · rw [he0, pow_zero, inv_one, one_mul, hr3_val, pow_zero, inv_one, one_mul]
              simp only [M, step4LimitDMat, Matrix.of_apply, show a.1 ≤ s by omega,
                show ¬ (s ≤ a.1 ∧ m.1 = 1) by omega, ↓reduceIte, add_zero, m, c]
        · -- `a.1 > s`:
          have ha_gt : ¬ a.1 ≤ s := by omega
          by_cases hm1 : m.1 = 1
          · let r1 : Reg0 K := C0 (∑ y : B₁, tourEntry (K := K) (E1 c y) * lagWt w1 y * w1 y ^ (a.1 - (s + 1)))
            refine ⟨r1, ?_, ?_⟩
            · simp only [r1, eval0_C0, limD, Matrix.of_apply, ha_lt, hm1, has, ↓reduceIte, m, c]
            · rw [he0, pow_zero, inv_one, one_mul]
              simp only [M, step4LimitDMat, Matrix.of_apply, ha_gt, show s ≤ a.1 ∧ m.1 = 1 from ⟨by omega, hm1⟩,
                has, ↓reduceIte, zero_add, m, c]
              simp only [r1, C0_val, map_sum, map_mul, map_pow, tourEntry_map]
              exact Finset.sum_congr rfl fun y _ => by rw [hlag_w1_alg y]
          · refine ⟨0, ?_, ?_⟩
            · simp only [map_zero, limD, Matrix.of_apply, ha_lt, hm1, ↓reduceIte, m, c]
            · simp only [ZeroMemClass.coe_zero, he0, pow_zero, inv_one, one_mul, M, step4LimitDMat, Matrix.of_apply,
                ha_gt, show ¬ (s ≤ a.1 ∧ m.1 = 1) by omega, ↓reduceIte, add_zero, m, c]
    choose R_reg hR_ev hR_val using hrow
    let R_mat : Matrix (Fin (2 * s)) (Fin (2 * s)) (Reg0 K) := Matrix.of R_reg
    -- Compute `limD.det` as block upper-triangular `(Fin s ⊕ Fin s) ≃ Fin (2 * s)`!
    let eS : (Fin s ⊕ Fin s) ≃ Fin (2 * s) := finSumFinEquiv.trans (finCongr (by omega))
    have hlimD_det : limD.det = P₁⁻¹ ^ s *
        (hankelBorderMat w3' s (fun c x => E3 c x.1)).det *
        (shiftedBRMat w1 s E1 (fun c => E3 c xstar)).det := by
      have hreidx : limD.reindex eS.symm eS.symm =
          Matrix.fromBlocks
            (P₁⁻¹ • hankelBorderMat w3' s (fun c x => E3 c x.1))
            (Matrix.of fun r c => limD (eS (Sum.inl r)) (eS (Sum.inr c)))
            0
            (shiftedBRMat w1 s E1 (fun c => E3 c xstar)) := by
        have heS_inl : ∀ k : Fin s, finProdFinEquiv.symm (eS (Sum.inl k)) = (0, k) := fun k => by
          apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]
          apply Fin.ext; simp [eS, finProdFinEquiv]
        have heS_inr : ∀ k : Fin s, finProdFinEquiv.symm (eS (Sum.inr k)) = (1, k) := fun k => by
          apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]
          apply Fin.ext; simp [eS, finProdFinEquiv]
        ext x y
        rcases x with r | r <;> rcases y with c | c
        · have hr : (eS (Sum.inl r)).1 = r.1 := by simp [eS]
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁,
            Matrix.smul_apply, smul_eq_mul, hankelBorderMat, limD, Matrix.of_apply, heS_inl, hr,
            show r.1 < s from r.2, Fin.val_zero, add_zero, show r.1 ≠ s by omega, ↓reduceIte]
          rfl
        · rfl
        · have hr : (eS (Sum.inr r)).1 = s + r.1 := by simp [eS]; omega
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply, limD, Matrix.of_apply, heS_inl, hr, show ¬ s + r.1 < s by omega,
            Fin.val_zero, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
        · have hr : (eS (Sum.inr r)).1 = s + r.1 := by simp [eS]; omega
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₂,
            limD, shiftedBRMat, Matrix.of_apply, heS_inr, hr, show ¬ s + r.1 < s by omega,
            Fin.val_one, ↓reduceIte, P₁]
          by_cases hr0 : r.1 = 0
          · simp [hr0]
          · simp [hr0, show s + r.1 ≠ s by omega, show s + r.1 - (s + 1) = r.1 - 1 by omega]
      rw [← Matrix.det_reindex_self eS.symm, hreidx, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
        Fintype.card_fin, mul_assoc]
    refine ⟨R_mat.det, ?_, ?_⟩
    · rw [RingHom.map_det eval0 R_mat]
      have hmap : R_mat.map eval0 = limD := by ext a cm; exact hR_ev a cm
      change (R_mat.map eval0).det = _
      rw [hmap, hlimD_det]
    · have hmat : (Matrix.diagonal fun a : Fin (2 * s) => (ζ ^ eR a)⁻¹) * M = R_mat.map (Reg0 K).subtype := by
        ext a cm; rw [Matrix.diagonal_mul]; exact (hR_val a cm).symm
      have hdet_eq := congrArg Matrix.det hmat
      rw [Matrix.det_mul, Matrix.det_diagonal,
        show (R_mat.map (Reg0 K).subtype).det = (Reg0 K).subtype R_mat.det from (RingHom.map_det (Reg0 K).subtype R_mat).symm] at hdet_eq
      have hsum_eR : (∑ a : Fin (2 * s), eR a) = s := by
        have hbij : (∑ a : Fin (2 * s), eR a) = ∑ x : Fin s ⊕ Fin s, eR (eS x) := (eS.sum_comp eR).symm
        rw [hbij, Fintype.sum_sum_type]
        have h1 : (∑ r : Fin s, eR (eS (Sum.inl r))) = s := by
          have : ∀ r : Fin s, eR (eS (Sum.inl r)) = 1 := fun r => by simp [eR, eS, r.2]
          simp [this]
        have h2 : (∑ r : Fin s, eR (eS (Sum.inr r))) = 0 := by
          have : ∀ r : Fin s, eR (eS (Sum.inr r)) = 0 := fun r => by simp [eR, eS]
          simp [this]
        rw [h1, h2, add_zero]
      have hprod : (∏ a : Fin (2 * s), (ζ ^ eR a)⁻¹) = (ζ ^ s)⁻¹ := by
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hsum_eR]
      rw [hprod] at hdet_eq
      have hmul := congrArg (ζ ^ s * ·) hdet_eq
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero s hζ_ne), one_mul] at hmul
      exact hmul
  · -- Part 2: `(hankelBorderMat w3 (s + 1) ...).det = ζ ^ (s + 1) * V_reg * tourEntry (augF2Mat ...).det`!
    intro E3 h3
    rw [det_hankelBorder_exact eB₃ hw3_inj (Fin.lastCases h3 E3), hV_val]

/-- **Step 5 + Step 4 Combined Witness for a Single `minorD2s` (`step45_D_witness`):**
Given `|B₃| = s + 2`, `|B₁| = s + 1`, `AffColIndep E1`, and `x_* ∈ B₃` with `c3 x_* = 1`
(where `(augF2Mat eB3x E3).det = c3 x_*`), there exists a char-2 field `K` and injective
`w : B₃ ⊕ B₁ → K` with `minorD2s w s E ≠ 0`! -/
lemma step45_D_witness {B₃ B₁ : Type} [Fintype B₃] [DecidableEq B₃] [Fintype B₁] [DecidableEq B₁]
    {s : ℕ} (hs : 1 ≤ s)
    (hB3 : Fintype.card B₃ = s + 2) (hB1 : Fintype.card B₁ = s + 1)
    (E : Fin s → (B₃ ⊕ B₁) → ZMod 2)
    (hInd1 : AffColIndep (fun c (y : B₁) => E c (Sum.inr y)))
    (xstar : B₃)
    (hxstar : ∀ eB3x : Fin (s + 1) ≃ {x : B₃ // x ≠ xstar},
      (augF2Mat eB3x (fun c x => E c (Sum.inl x.1))).det = 1) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : (B₃ ⊕ B₁) → K),
      Function.Injective w ∧ minorD2s w s E ≠ 0 := by
  let eB₃ : Fin (s + 2) ≃ B₃ := (Fintype.equivFinOfCardEq hB3).symm
  let eB₁ : Fin (s + 1) ≃ B₁ := (Fintype.equivFinOfCardEq hB1).symm
  let B₃' := {x : B₃ // x ≠ xstar}
  have hcard3' : Fintype.card B₃' = s + 1 := by
    have : Fintype.card B₃' = (Finset.univ.erase xstar).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp [Finset.mem_erase]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hB3]; omega
  let eB3' : Fin (s + 1) ≃ B₃' := (Fintype.equivFinOfCardEq hcard3').symm
  let K0 := GenField (s + 1) (ZMod 2)
  let _ : Field K0 := inferInstance
  let _ : CharP K0 2 := charP_genField_zmod2 (s + 1)
  let w3' : B₃' → K0 := fun x => genNodes (s + 1) (ZMod 2) (eB3'.symm x)
  let w1 : B₁ → K0 := fun y => genNodes (s + 1) (ZMod 2) (eB₁.symm y)
  have hw3' : Function.Injective w3' := (genNodes_injective (s + 1) (ZMod 2)).comp eB3'.symm.injective
  have hw1 : Function.Injective w1 := (genNodes_injective (s + 1) (ZMod 2)).comp eB₁.symm.injective
  have hw1_ne : ∀ y : B₁, w1 y ≠ 0 := fun y => genNodes_zmod2_ne_zero (s + 1) (eB₁.symm y)
  rcases exists_alpha_of_affColIndep eB₁ (fun c y => E c (Sum.inr y)) hInd1 (fun c => E c (Sum.inl xstar)) with
    ⟨α, hα_sum, hα_rel⟩
  rcases step5_zeta_infty hs hB3 xstar eB₃ eB3' w3' hw3' w1 hw1 hw1_ne with
    ⟨w3, _, hw3_inj, _, hD5_all, _⟩
  rcases hD5_all (fun c x => E c (Sum.inl x)) (fun c y => E c (Sum.inr y)) with ⟨D5_reg, hD5_ev, hD5_val⟩
  have hD5_ne : (step4LimitDMat w3 (fun y => (C0 (w1 y) : RatFunc K0)) s
      (fun c x => E c (Sum.inl x)) (fun c y => E c (Sum.inr y))).det ≠ 0 := by
    rw [hD5_val]
    have hζ_ne : (RatFunc.X : RatFunc K0) ≠ 0 := by rw [← eps0_val]; exact eps0_ne_zero
    refine mul_ne_zero (pow_ne_zero s hζ_ne) fun h0 => ?_
    have hreg0 : D5_reg = 0 := (Reg0 K0).subtype_injective (by simpa using h0)
    have hev := congrArg eval0 hreg0
    rw [map_zero, hD5_ev] at hev
    rw [det_hankelBorder_exact eB3' hw3' (fun c x => E c (Sum.inl x.1)), hxstar eB3', tourEntry_one, mul_one,
      det_shifted_schur_vandermonde hs eB₁ hw1 hw1_ne (fun c y => E c (Sum.inr y)) hInd1
        (fun c => E c (Sum.inl xstar)) α hα_sum hα_rel] at hev
    have hP₁_ne : (∏ y : B₁, w1 y) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => hw1_ne y
    have hV3_ne : (Matrix.vandermonde (w3' ∘ eB3')).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (hw3' (by simpa using h) |> eB3'.injective).symm
    have hV1_ne : (Matrix.vandermonde (w1 ∘ eB₁)).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (hw1 (by simpa using h) |> eB₁.injective).symm
    have hlin_ne : (∑ y : B₁, tourEntry (K := K0) (α y) * w1 y) ≠ 0 :=
      genNodes_linear_ne_zero_of_sum_one eB₁ α hα_sum
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero s (inv_ne_zero hP₁_ne)) (inv_ne_zero hV3_ne))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hP₁_ne) (inv_ne_zero hV1_ne)) hlin_ne) hev
  let w1_ext : B₁ → RatFunc K0 := fun y => C0 (w1 y)
  have hw1_ext : Function.Injective w1_ext := fun a b hab => by
    have hev := congrArg eval0 (Subtype.ext hab : (C0 (w1 a) : Reg0 K0) = C0 (w1 b))
    simp only [eval0_C0] at hev; exact hw1 hev
  have hw1_ext_ne : ∀ y : B₁, w1_ext y ≠ 0 := fun y h0 =>
    hw1_ne y (by have := congrArg eval0 (Subtype.ext h0 : (C0 (w1 y) : Reg0 K0) = 0); simpa [eval0_C0] using this)
  rcases step4_t_infty hs hB3 hB1 w3 hw3_inj w1_ext hw1_ext hw1_ext_ne with ⟨w, E_D, _, hw_inj, hD4_all, _⟩
  rcases hD4_all E with ⟨D4_reg, hD4_ev, hD4_val⟩
  have hne4 : minorD2s w s E ≠ 0 := by
    let _ : Field (RatFunc K0) := inferInstance
    let _ : Field (RatFunc (RatFunc K0)) := inferInstance
    rw [hD4_val]
    have ht_ne : (RatFunc.X : RatFunc (RatFunc K0)) ≠ 0 := by rw [← eps0_val]; exact eps0_ne_zero
    refine mul_ne_zero (pow_ne_zero E_D ht_ne) fun h0 => ?_
    have hreg0 : D4_reg = 0 := (Reg0 (RatFunc K0)).subtype_injective (by simpa using h0)
    have hev := congrArg eval0 hreg0
    rw [map_zero, hD4_ev] at hev
    exact hD5_ne hev
  exact ⟨RatFunc (RatFunc K0), inferInstance, inferInstance, w, hw_inj, hne4⟩

/-- **Step 5 + Step 4 Combined Witness for `Ψ = D₂ A₁ + D₁ A₂` (`step45_Psi_witness`):**
Given `|B₃| = s + 2`, `|B₁| = s + 1`, `AffColIndep` on `B₁` for BOTH `E₁, E₂`, and `x_* ∈ B₃`
with `c3_2 x_* * ε₁ + c3_1 x_* * ε₂ = 1`, there exists a char-2 field `K` and injective
`w : B₃ ⊕ B₁ → K` with `minorD2s w s E₂ * (augBorderMat2s w s E₁ h₁).det + minorD2s w s E₁ * (augBorderMat2s w s E₂ h₂).det ≠ 0`! -/
lemma step45_Psi_witness {B₃ B₁ : Type} [Fintype B₃] [DecidableEq B₃] [Fintype B₁] [DecidableEq B₁]
    {s : ℕ} (hs : 1 ≤ s)
    (hB3 : Fintype.card B₃ = s + 2) (hB1 : Fintype.card B₁ = s + 1)
    (E₁ E₂ : Fin s → (B₃ ⊕ B₁) → ZMod 2) (h₁ h₂ : (B₃ ⊕ B₁) → ZMod 2)
    (hInd1 : AffColIndep (fun c (y : B₁) => E₁ c (Sum.inr y)))
    (hInd2 : AffColIndep (fun c (y : B₁) => E₂ c (Sum.inr y)))
    (c3_1 c3_2 : B₃ → ZMod 2)
    (hc1_minor : ∀ (x : B₃) (eB3x : Fin (s + 1) ≃ {y : B₃ // y ≠ x}),
      (augF2Mat eB3x (fun c y => E₁ c (Sum.inl y.1))).det = c3_1 x)
    (hc2_minor : ∀ (x : B₃) (eB3x : Fin (s + 1) ≃ {y : B₃ // y ≠ x}),
      (augF2Mat eB3x (fun c y => E₂ c (Sum.inl y.1))).det = c3_2 x)
    (xstar : B₃)
    (hxstar : c3_2 xstar * (∑ x : B₃, c3_1 x * h₁ (Sum.inl x)) +
              c3_1 xstar * (∑ x : B₃, c3_2 x * h₂ (Sum.inl x)) = 1) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : (B₃ ⊕ B₁) → K),
      Function.Injective w ∧
      minorD2s w s E₂ * (augBorderMat2s w s E₁ h₁).det +
      minorD2s w s E₁ * (augBorderMat2s w s E₂ h₂).det ≠ 0 := by
  let eB₃ : Fin (s + 2) ≃ B₃ := (Fintype.equivFinOfCardEq hB3).symm
  let eB₁ : Fin (s + 1) ≃ B₁ := (Fintype.equivFinOfCardEq hB1).symm
  let B₃' := {x : B₃ // x ≠ xstar}
  have hcard3' : Fintype.card B₃' = s + 1 := by
    have : Fintype.card B₃' = (Finset.univ.erase xstar).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp [Finset.mem_erase]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hB3]; omega
  let eB3' : Fin (s + 1) ≃ B₃' := (Fintype.equivFinOfCardEq hcard3').symm
  let K0 := GenField (s + 1) (ZMod 2)
  let _ : Field K0 := inferInstance
  let _ : CharP K0 2 := charP_genField_zmod2 (s + 1)
  let w3' : B₃' → K0 := fun x => genNodes (s + 1) (ZMod 2) (eB3'.symm x)
  let w1 : B₁ → K0 := fun y => genNodes (s + 1) (ZMod 2) (eB₁.symm y)
  have hw3' : Function.Injective w3' := (genNodes_injective (s + 1) (ZMod 2)).comp eB3'.symm.injective
  have hw1 : Function.Injective w1 := (genNodes_injective (s + 1) (ZMod 2)).comp eB₁.symm.injective
  have hw1_ne : ∀ y : B₁, w1 y ≠ 0 := fun y => genNodes_zmod2_ne_zero (s + 1) (eB₁.symm y)
  rcases exists_alpha_of_affColIndep eB₁ (fun c y => E₁ c (Sum.inr y)) hInd1 (fun c => E₁ c (Sum.inl xstar)) with
    ⟨α₁, hα₁_sum, hα₁_rel⟩
  rcases exists_alpha_of_affColIndep eB₁ (fun c y => E₂ c (Sum.inr y)) hInd2 (fun c => E₂ c (Sum.inl xstar)) with
    ⟨α₂, hα₂_sum, hα₂_rel⟩
  rcases step5_zeta_infty hs hB3 xstar eB₃ eB3' w3' hw3' w1 hw1 hw1_ne with
    ⟨w3, V_reg, hw3_inj, hV_ev, hD5_all, hA5_all⟩
  rcases hD5_all (fun c x => E₁ c (Sum.inl x)) (fun c y => E₁ c (Sum.inr y)) with ⟨D5_1, hD5_1_ev, hD5_1_val⟩
  rcases hD5_all (fun c x => E₂ c (Sum.inl x)) (fun c y => E₂ c (Sum.inr y)) with ⟨D5_2, hD5_2_ev, hD5_2_val⟩
  let ε₁ : ZMod 2 := ∑ x : B₃, c3_1 x * h₁ (Sum.inl x)
  let ε₂ : ZMod 2 := ∑ x : B₃, c3_2 x * h₂ (Sum.inl x)
  have hε₁ : (augF2Mat eB₃ (Fin.lastCases (fun x => h₁ (Sum.inl x)) (fun c x => E₁ c (Sum.inl x)))).det = ε₁ :=
    det_augF2Mat_lastCases_eq_dot eB₃ (fun c x => E₁ c (Sum.inl x)) (fun x => h₁ (Sum.inl x)) c3_1 hc1_minor
  have hε₂ : (augF2Mat eB₃ (Fin.lastCases (fun x => h₂ (Sum.inl x)) (fun c x => E₂ c (Sum.inl x)))).det = ε₂ :=
    det_augF2Mat_lastCases_eq_dot eB₃ (fun c x => E₂ c (Sum.inl x)) (fun x => h₂ (Sum.inl x)) c3_2 hc2_minor
  let w1_ext : B₁ → RatFunc K0 := fun y => C0 (w1 y)
  have hw1_ext : Function.Injective w1_ext := fun a b hab => by
    have hev := congrArg eval0 (Subtype.ext hab : (C0 (w1 a) : Reg0 K0) = C0 (w1 b))
    simp only [eval0_C0] at hev; exact hw1 hev
  have hw1_ext_ne : ∀ y : B₁, w1_ext y ≠ 0 := fun y h0 =>
    hw1_ne y (by have := congrArg eval0 (Subtype.ext h0 : (C0 (w1 y) : Reg0 K0) = 0); simpa [eval0_C0] using this)
  -- Show the Step-4 limit expression `Ψ₄ ≠ 0` in `RatFunc K0`!
  have hΨ4_ne :
      (step4LimitDMat w3 w1_ext s (fun c x => E₂ c (Sum.inl x)) (fun c y => E₂ c (Sum.inr y))).det *
        ((∏ y : B₁, w1_ext y)⁻¹ ^ (s + 1) *
          (hankelBorderMat w3 (s + 1) (Fin.lastCases (fun x => h₁ (Sum.inl x)) (fun c x => E₁ c (Sum.inl x)))).det *
          (hankelBorderMat w1_ext s (fun c y => E₁ c (Sum.inr y))).det) +
      (step4LimitDMat w3 w1_ext s (fun c x => E₁ c (Sum.inl x)) (fun c y => E₁ c (Sum.inr y))).det *
        ((∏ y : B₁, w1_ext y)⁻¹ ^ (s + 1) *
          (hankelBorderMat w3 (s + 1) (Fin.lastCases (fun x => h₂ (Sum.inl x)) (fun c x => E₂ c (Sum.inl x)))).det *
          (hankelBorderMat w1_ext s (fun c y => E₂ c (Sum.inr y))).det) ≠ 0 := by
    rw [hD5_1_val, hD5_2_val, hA5_all, hA5_all, hε₁, hε₂]
    have hH1_1 : (hankelBorderMat w1_ext s (fun c y => E₁ c (Sum.inr y))).det =
        (Matrix.vandermonde (w1_ext ∘ eB₁)).det⁻¹ := by
      rw [det_hankelBorder_exact eB₁ hw1_ext, augF2Mat_det_eq_one_of_affColIndep eB₁ _ hInd1, tourEntry_one, mul_one]
    have hH1_2 : (hankelBorderMat w1_ext s (fun c y => E₂ c (Sum.inr y))).det =
        (Matrix.vandermonde (w1_ext ∘ eB₁)).det⁻¹ := by
      rw [det_hankelBorder_exact eB₁ hw1_ext, augF2Mat_det_eq_one_of_affColIndep eB₁ _ hInd2, tourEntry_one, mul_one]
    rw [hH1_1, hH1_2]
    let ζ : RatFunc K0 := RatFunc.X
    have hζ_ne : ζ ≠ 0 := by dsimp only [ζ]; rw [← eps0_val]; exact eps0_ne_zero
    have hP₁_ne : (∏ y : B₁, w1_ext y) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => hw1_ext_ne y
    have hV1_ext_ne : (Matrix.vandermonde (w1_ext ∘ eB₁)).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (hw1_ext (by simpa using h) |> eB₁.injective).symm
    let regSum : Reg0 K0 :=
      D5_2 * C0 (tourEntry (K := K0) ε₁) + D5_1 * C0 (tourEntry (K := K0) ε₂)
    have hfac :
        (ζ ^ s * (D5_2 : RatFunc K0)) * ((∏ y : B₁, w1_ext y)⁻¹ ^ (s + 1) *
          (ζ ^ (s + 1) * (V_reg : RatFunc K0) * tourEntry (K := RatFunc K0) ε₁) *
          (Matrix.vandermonde (w1_ext ∘ eB₁)).det⁻¹) +
        (ζ ^ s * (D5_1 : RatFunc K0)) * ((∏ y : B₁, w1_ext y)⁻¹ ^ (s + 1) *
          (ζ ^ (s + 1) * (V_reg : RatFunc K0) * tourEntry (K := RatFunc K0) ε₂) *
          (Matrix.vandermonde (w1_ext ∘ eB₁)).det⁻¹) =
        (ζ ^ (2 * s + 1) * (∏ y : B₁, w1_ext y)⁻¹ ^ (s + 1) * (Matrix.vandermonde (w1_ext ∘ eB₁)).det⁻¹ *
          (V_reg : RatFunc K0)) * (regSum : RatFunc K0) := by
      have hteC : ∀ z : ZMod 2, (C0 (tourEntry (K := K0) z) : RatFunc K0) = tourEntry (K := RatFunc K0) z := fun z => by
        rw [C0_val, tourEntry_map]
      simp only [regSum, Subring.coe_add, Subring.coe_mul, hteC]
      have hpow : ζ ^ (2 * s + 1) = ζ ^ s * ζ ^ (s + 1) := by rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
    rw [hfac]
    have hV_reg_ne : (V_reg : RatFunc K0) ≠ 0 := fun h0 => by
      have hreg0 : V_reg = 0 := (Reg0 K0).subtype_injective (by simpa using h0)
      have hev := congrArg eval0 hreg0
      rw [map_zero, hV_ev] at hev
      have hV3_ne : (Matrix.vandermonde (w3' ∘ eB3')).det ≠ 0 := by
        rw [Matrix.det_vandermonde]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (hw3' (by simpa using h) |> eB3'.injective).symm
      exact inv_ne_zero hV3_ne hev
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hζ_ne)
      (pow_ne_zero _ (inv_ne_zero hP₁_ne))) (inv_ne_zero hV1_ext_ne)) hV_reg_ne) fun h0 => ?_
    have hreg0 : regSum = 0 := (Reg0 K0).subtype_injective (by simpa using h0)
    have hev := congrArg eval0 hreg0
    rw [map_zero] at hev
    simp only [regSum, map_add, map_mul, eval0_C0, hD5_1_ev, hD5_2_ev] at hev
    rw [det_hankelBorder_exact eB3' hw3' (fun c x => E₁ c (Sum.inl x.1)), hc1_minor xstar eB3',
      det_hankelBorder_exact eB3' hw3' (fun c x => E₂ c (Sum.inl x.1)), hc2_minor xstar eB3',
      det_shifted_schur_vandermonde hs eB₁ hw1 hw1_ne (fun c y => E₁ c (Sum.inr y)) hInd1
        (fun c => E₁ c (Sum.inl xstar)) α₁ hα₁_sum hα₁_rel,
      det_shifted_schur_vandermonde hs eB₁ hw1 hw1_ne (fun c y => E₂ c (Sum.inr y)) hInd2
        (fun c => E₂ c (Sum.inl xstar)) α₂ hα₂_sum hα₂_rel] at hev
    let C : K0 := (∏ y : B₁, w1 y)⁻¹ ^ s * (Matrix.vandermonde (w3' ∘ eB3')).det⁻¹ *
      (∏ y : B₁, w1 y)⁻¹ * (Matrix.vandermonde (w1 ∘ eB₁)).det⁻¹
    have hC_ne : C ≠ 0 := by
      have hP0_ne : (∏ y : B₁, w1 y) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => hw1_ne y
      have hV3_ne : (Matrix.vandermonde (w3' ∘ eB3')).det ≠ 0 := by
        rw [Matrix.det_vandermonde]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (hw3' (by simpa using h) |> eB3'.injective).symm
      have hV1_ne : (Matrix.vandermonde (w1 ∘ eB₁)).det ≠ 0 := by
        rw [Matrix.det_vandermonde]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (hw1 (by simpa using h) |> eB₁.injective).symm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero s (inv_ne_zero hP0_ne))
        (inv_ne_zero hV3_ne)) (inv_ne_zero hP0_ne)) (inv_ne_zero hV1_ne)
    have hcol :
        ((∏ y : B₁, w1 y)⁻¹ ^ s * ((Matrix.vandermonde (w3' ∘ eB3')).det⁻¹ * tourEntry (K := K0) (c3_2 xstar)) *
          ((∏ y : B₁, w1 y)⁻¹ * (Matrix.vandermonde (w1 ∘ eB₁)).det⁻¹ * ∑ y : B₁, tourEntry (K := K0) (α₂ y) * w1 y)) *
          tourEntry (K := K0) ε₁ +
        ((∏ y : B₁, w1 y)⁻¹ ^ s * ((Matrix.vandermonde (w3' ∘ eB3')).det⁻¹ * tourEntry (K := K0) (c3_1 xstar)) *
          ((∏ y : B₁, w1 y)⁻¹ * (Matrix.vandermonde (w1 ∘ eB₁)).det⁻¹ * ∑ y : B₁, tourEntry (K := K0) (α₁ y) * w1 y)) *
          tourEntry (K := K0) ε₂ =
        C * (tourEntry (K := K0) (c3_2 xstar * ε₁) * (∑ y : B₁, tourEntry (K := K0) (α₂ y) * w1 y) +
             tourEntry (K := K0) (c3_1 xstar * ε₂) * (∑ y : B₁, tourEntry (K := K0) (α₁ y) * w1 y)) := by
      simp only [C, tourEntry_mul]; ring
    rw [hcol] at hev
    have hlin0 : tourEntry (K := K0) (c3_2 xstar * ε₁) * (∑ y : B₁, tourEntry (K := K0) (α₂ y) * w1 y) +
        tourEntry (K := K0) (c3_1 xstar * ε₂) * (∑ y : B₁, tourEntry (K := K0) (α₁ y) * w1 y) = 0 :=
      (mul_eq_zero.mp hev).resolve_left hC_ne
    -- Since `c3_2 xstar * ε₁ + c3_1 xstar * ε₂ = 1`, EXACTLY ONE of the two coefficients is `1` and the other is `0`!
    have hbit : (c3_2 xstar * ε₁ = 1 ∧ c3_1 xstar * ε₂ = 0) ∨ (c3_2 xstar * ε₁ = 0 ∧ c3_1 xstar * ε₂ = 1) := by
      have hxor : ∀ a b : ZMod 2, a + b = 1 → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by decide
      exact hxor _ _ hxstar
    rcases hbit with ⟨h1, h0⟩ | ⟨h0, h1⟩
    · rw [h1, h0, tourEntry_one, tourEntry_zero, one_mul, zero_mul, add_zero] at hlin0
      exact genNodes_linear_ne_zero_of_sum_one eB₁ α₂ hα₂_sum hlin0
    · rw [h0, h1, tourEntry_zero, tourEntry_one, zero_mul, one_mul, zero_add] at hlin0
      exact genNodes_linear_ne_zero_of_sum_one eB₁ α₁ hα₁_sum hlin0
  -- Lift `hΨ4_ne` from Step 4 to `RatFunc (RatFunc K0)`!
  rcases step4_t_infty hs hB3 hB1 w3 hw3_inj w1_ext hw1_ext hw1_ext_ne with ⟨w, E_D, E_A, hw_inj, hD4_all, hA4_all⟩
  rcases hD4_all E₁ with ⟨D4_1, hD4_1_ev, hD4_1_val⟩
  rcases hD4_all E₂ with ⟨D4_2, hD4_2_ev, hD4_2_val⟩
  rcases hA4_all E₁ h₁ with ⟨A4_1, hA4_1_ev, hA4_1_val⟩
  rcases hA4_all E₂ h₂ with ⟨A4_2, hA4_2_ev, hA4_2_val⟩
  have hne4 : minorD2s w s E₂ * (augBorderMat2s w s E₁ h₁).det +
      minorD2s w s E₁ * (augBorderMat2s w s E₂ h₂).det ≠ 0 := by
    let _ : Field (RatFunc K0) := inferInstance
    let _ : Field (RatFunc (RatFunc K0)) := inferInstance
    rw [hD4_1_val, hD4_2_val, hA4_1_val, hA4_2_val]
    let t : RatFunc (RatFunc K0) := RatFunc.X
    have ht_ne : t ≠ 0 := by dsimp only [t]; rw [← eps0_val]; exact eps0_ne_zero
    let reg4 : Reg0 (RatFunc K0) := D4_2 * A4_1 + D4_1 * A4_2
    have hfac4 : (t ^ E_D * (D4_2 : RatFunc (RatFunc K0))) * (t ^ E_A * (A4_1 : RatFunc (RatFunc K0))) +
        (t ^ E_D * (D4_1 : RatFunc (RatFunc K0))) * (t ^ E_A * (A4_2 : RatFunc (RatFunc K0))) =
        t ^ (E_D + E_A) * (reg4 : RatFunc (RatFunc K0)) := by
      simp only [reg4, Subring.coe_add, Subring.coe_mul, pow_add]; ring
    rw [hfac4]
    refine mul_ne_zero (pow_ne_zero _ ht_ne) fun h0 => ?_
    have hreg0 : reg4 = 0 := (Reg0 (RatFunc K0)).subtype_injective (by simpa using h0)
    have hev := congrArg eval0 hreg0
    rw [map_zero] at hev
    simp only [reg4, map_add, map_mul, hD4_1_ev, hD4_2_ev, hA4_1_ev, hA4_2_ev] at hev
    exact hΨ4_ne hev
  exact ⟨RatFunc (RatFunc K0), inferInstance, inferInstance, w, hw_inj, hne4⟩

end Step5ZetaLimit

/-! ### Section 4: Simultaneous `GenField` Transport of `(D₁, D₂, Ψ)` -/

section EmbedDPsi

/-- **Simultaneous `GenField` Transport (`embed_D_Psi_genField`):**
Given `|R'| = M`, `E₁, E₂ : Fin s → R' → ZMod 2`, `h₁, h₂ : R' → ZMod 2`, and THREE separate
char-2 witnesses showing `D₁ ≠ 0`, `D₂ ≠ 0`, and `D₂ A₁ + D₁ A₂ ≠ 0`, ALL THREE hold
SIMULTANEOUSLY at the single generic point `w0G := genNodes M (ZMod 2) ∘ eR'`! -/
lemma embed_D_Psi_genField {R' : Type} [Fintype R'] [DecidableEq R'] {s M : ℕ}
    (eR' : R' ≃ Fin M)
    (E₁ E₂ : Fin s → R' → ZMod 2) (h₁ h₂ : R' → ZMod 2)
    (hw1 : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R' → K), Function.Injective w ∧ minorD2s w s E₁ ≠ 0)
    (hw2 : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R' → K), Function.Injective w ∧ minorD2s w s E₂ ≠ 0)
    (hw3 : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R' → K), Function.Injective w ∧
      minorD2s w s E₂ * (augBorderMat2s w s E₁ h₁).det + minorD2s w s E₁ * (augBorderMat2s w s E₂ h₂).det ≠ 0) :
    let w0G : R' → GenField M (ZMod 2) := fun x => genNodes M (ZMod 2) (eR' x)
    minorD2s w0G s E₁ ≠ 0 ∧ minorD2s w0G s E₂ ≠ 0 ∧
    minorD2s w0G s E₂ * (augBorderMat2s w0G s E₁ h₁).det +
    minorD2s w0G s E₁ * (augBorderMat2s w0G s E₂ h₂).det ≠ 0 := by
  -- Define polynomial versions `P_D E` and `P_A E h` in `MvPolynomial (Fin M) (ZMod 2)` clearing `lagWt` by `deltaComplPoly`!
  let matD_poly : (Fin s → R' → ZMod 2) → Matrix (Fin (2 * s)) (Fin (2 * s)) (MvPolynomial (Fin M) (ZMod 2)) :=
    fun E => Matrix.of fun a cm =>
      let m := (finProdFinEquiv.symm cm).1
      let c := (finProdFinEquiv.symm cm).2
      ∑ x : R', MvPolynomial.C (E c x) * deltaComplPoly M (ZMod 2) (eR' x) * MvPolynomial.X (eR' x) ^ (a.1 + m.1)
  let matA_poly : (Fin s → R' → ZMod 2) → (R' → ZMod 2) →
      Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) (MvPolynomial (Fin M) (ZMod 2)) :=
    fun E h => Matrix.of fun a j =>
      Fin.lastCases
        (∑ x : R', MvPolynomial.C (h x) * deltaComplPoly M (ZMod 2) (eR' x) * MvPolynomial.X (eR' x) ^ a.1)
        (fun cm =>
          let m := (finProdFinEquiv.symm cm).1
          let c := (finProdFinEquiv.symm cm).2
          ∑ x : R', MvPolynomial.C (E c x) * deltaComplPoly M (ZMod 2) (eR' x) * MvPolynomial.X (eR' x) ^ (a.1 + m.1))
        j
  have hcast : ∀ {K : Type} [Field K] [CharP K 2] (z : ZMod 2),
      ZMod.castHom (dvd_refl 2) K z = tourEntry (K := K) z := fun z => by
    have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases hz2 z with h | h <;> simp [h, tourEntry]
  have hlag_comp : ∀ {K : Type} [Field K] {w : R' → K} (x : R'),
      Harborth.Paper1.lagrangeWeight (w ∘ eR'.symm) (eR' x) = lagWt w x := fun x => by
    unfold Harborth.Paper1.lagrangeWeight lagWt
    congr 1
    refine Finset.prod_bij (fun r _ => eR'.symm r)
      (fun r hr => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hr).1 (by rw [← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => eR'.symm.injective h)
      (fun y hy => ⟨eR' y, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (eR'.injective h), Finset.mem_univ _⟩, eR'.symm_apply_apply y⟩)
      (fun r _ => by simp)
  have heval_D : ∀ {K : Type} [Field K] [CharP K 2] {w : R' → K} (hw : Function.Injective w)
      (E : Fin s → R' → ZMod 2),
      MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm) (matD_poly E).det =
      (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm) (deltaAllPoly M (ZMod 2))) ^ (2 * s) *
        minorD2s w s E := fun {K} _ _ {w} hw E => by
    rw [RingHom.map_det]
    have hmat : (matD_poly E).map (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm)) =
        MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm) (deltaAllPoly M (ZMod 2)) •
        (borderMat2s w s E).submatrix (Fin.last (2 * s)).succAbove id := by
      ext a cm
      simp only [matD_poly, borderMat2s, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
        Fin.succAbove_last, id_eq, Matrix.of_apply, Fin.val_castSucc, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X, eval₂_deltaCompl_eq (ZMod.castHom (dvd_refl 2) K) (hw.comp eR'.symm.injective),
        hcast, hlag_comp, Function.comp_apply, Equiv.symm_apply_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    change ((matD_poly E).map (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm))).det = _
    rw [hmat, Matrix.det_smul, Fintype.card_fin]; rfl
  have heval_A : ∀ {K : Type} [Field K] [CharP K 2] {w : R' → K} (hw : Function.Injective w)
      (E : Fin s → R' → ZMod 2) (h : R' → ZMod 2),
      MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm) (matA_poly E h).det =
      (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm) (deltaAllPoly M (ZMod 2))) ^ (2 * s + 1) *
        (augBorderMat2s w s E h).det := fun {K} _ _ {w} hw E h => by
    rw [RingHom.map_det]
    have hmat : (matA_poly E h).map (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm)) =
        MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm) (deltaAllPoly M (ZMod 2)) •
        augBorderMat2s w s E h := by
      ext a j
      refine Fin.lastCases ?_ ?_ j
      · simp only [matA_poly, augBorderMat2s, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Fin.lastCases_last, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
          eval₂_deltaCompl_eq (ZMod.castHom (dvd_refl 2) K) (hw.comp eR'.symm.injective), hcast, hlag_comp,
          Function.comp_apply, Equiv.symm_apply_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      · intro cm
        simp only [matA_poly, augBorderMat2s, borderMat2s, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Fin.lastCases_castSucc, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_sum,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
          eval₂_deltaCompl_eq (ZMod.castHom (dvd_refl 2) K) (hw.comp eR'.symm.injective), hcast, hlag_comp,
          Function.comp_apply, Equiv.symm_apply_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    change ((matA_poly E h).map (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm))).det = _
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have hdelta_ne : ∀ {K : Type} [Field K] {w : R' → K} (hw : Function.Injective w)
      (f : ZMod 2 →+* K),
      MvPolynomial.eval₂Hom f (w ∘ eR'.symm) (deltaAllPoly M (ZMod 2)) ≠ 0 := fun hw f => by
    unfold deltaAllPoly deltaPoly
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => Finset.prod_ne_zero_iff.mpr fun r hr =>
      sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 ((hw.comp eR'.symm.injective) h.symm)
  -- Generic transport lemma: if `P ∈ MvPolynomial (Fin M) (ZMod 2)` is nonzero, then `eval₂Hom w0G P ≠ 0`!
  let _ : CharP (GenField M (ZMod 2)) 2 := charP_genField_zmod2 M
  let w0G : R' → GenField M (ZMod 2) := fun x => genNodes M (ZMod 2) (eR' x)
  have hw0G : Function.Injective w0G := (genNodes_injective M (ZMod 2)).comp eR'.injective
  have hw0G_comp : w0G ∘ eR'.symm = genNodes M (ZMod 2) := by funext i; simp [w0G]
  have hhom_eq : ZMod.castHom (dvd_refl 2) (GenField M (ZMod 2)) = genBaseHom M (ZMod 2) := by
    apply RingHom.ext; intro z
    have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases hz2 z with rfl | rfl <;> simp
  have htrans : ∀ P : MvPolynomial (Fin M) (ZMod 2), P ≠ 0 →
      MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) (GenField M (ZMod 2))) (w0G ∘ eR'.symm) P ≠ 0 := fun P hP h0 => by
    rw [MvPolynomial.coe_eval₂Hom, hw0G_comp, hhom_eq, eval₂_genNodes_eq_algebraMap (ZMod 2)] at h0
    exact hP (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  refine ⟨?_, ?_, ?_⟩
  · -- `minorD2s w0G s E₁ ≠ 0`:
    have hP1 : (matD_poly E₁).det ≠ 0 := by
      rcases hw1 with ⟨K, _, _, w, hw, hne⟩
      intro h0
      have hev := congrArg (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm)) h0
      rw [map_zero, heval_D hw E₁] at hev
      exact mul_ne_zero (pow_ne_zero _ (hdelta_ne hw _)) hne hev
    have hne := htrans (matD_poly E₁).det hP1
    rw [heval_D hw0G E₁] at hne
    exact right_ne_zero_of_mul hne
  · -- `minorD2s w0G s E₂ ≠ 0`:
    have hP2 : (matD_poly E₂).det ≠ 0 := by
      rcases hw2 with ⟨K, _, _, w, hw, hne⟩
      intro h0
      have hev := congrArg (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm)) h0
      rw [map_zero, heval_D hw E₂] at hev
      exact mul_ne_zero (pow_ne_zero _ (hdelta_ne hw _)) hne hev
    have hne := htrans (matD_poly E₂).det hP2
    rw [heval_D hw0G E₂] at hne
    exact right_ne_zero_of_mul hne
  · -- `minorD2s w0G s E₂ * det A₁ + minorD2s w0G s E₁ * det A₂ ≠ 0`:
    let P_Psi : MvPolynomial (Fin M) (ZMod 2) :=
      (matD_poly E₂).det * (matA_poly E₁ h₁).det + (matD_poly E₁).det * (matA_poly E₂ h₂).det
    have hev_Psi : ∀ {K : Type} [Field K] [CharP K 2] {w : R' → K} (hw : Function.Injective w),
        MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm) P_Psi =
        (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm) (deltaAllPoly M (ZMod 2))) ^ (4 * s + 1) *
        (minorD2s w s E₂ * (augBorderMat2s w s E₁ h₁).det + minorD2s w s E₁ * (augBorderMat2s w s E₂ h₂).det) := fun hw => by
      simp only [P_Psi, map_add, map_mul, heval_D hw, heval_A hw]
      have hpow : (4 * s + 1 : ℕ) = 2 * s + (2 * s + 1) := by omega
      rw [hpow, pow_add]; ring
    have hP3 : P_Psi ≠ 0 := by
      rcases hw3 with ⟨K, _, _, w, hw, hne⟩
      intro h0
      have hev := congrArg (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR'.symm)) h0
      rw [map_zero, hev_Psi hw] at hev
      exact mul_ne_zero (pow_ne_zero _ (hdelta_ne hw _)) hne hev
    have hne := htrans P_Psi hP3
    rw [hev_Psi hw0G] at hne
    exact right_ne_zero_of_mul hne

end EmbedDPsi

/-! ### Section 5: Theorem 1.24 (`conjd_4s_plus_6`, ALL `s ≥ 1`) -/

section Theorem124

private lemma lagWt_comp_equiv {U V K : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Field K] (e : U ≃ V) (w : U → K) (p : U) :
    lagWt (w ∘ e.symm) (e p) = lagWt w p := by
  unfold lagWt; congr 1
  refine Finset.prod_bij (fun q _ => e.symm q)
    (fun q hq => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hq).1 (by rw [← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩)
    (fun _ _ _ _ h => e.symm.injective h)
    (fun r hr => ⟨e r, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hr).1 (e.injective h), Finset.mem_univ _⟩, e.symm_apply_apply r⟩)
    (fun q _ => by simp)

private lemma minorD2s_comp_equiv {U V K : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Field K] (e : U ≃ V) (w : U → K) (s : ℕ) (E : Fin s → V → ZMod 2) :
    minorD2s (w ∘ e.symm) s E = minorD2s w s (fun c p => E c (e p)) := by
  simp only [minorD2s, cramerVec]; congr 1; ext a cm
  simp only [Matrix.submatrix_apply, borderMat2s, Matrix.of_apply, id_eq]
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun p _ => by simp [lagWt_comp_equiv e w p]

private lemma augBorderMat2s_det_comp_equiv {U V K : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Field K] (e : U ≃ V) (w : U → K) (s : ℕ) (E : Fin s → V → ZMod 2) (h : V → ZMod 2) :
    (augBorderMat2s (w ∘ e.symm) s E h).det =
    (augBorderMat2s w s (fun c p => E c (e p)) (fun p => h (e p))).det := by
  congr 1; ext a j
  refine Fin.lastCases ?_ ?_ j
  · simp only [augBorderMat2s, Matrix.of_apply, Fin.lastCases_last]
    rw [← e.sum_comp]; exact Finset.sum_congr rfl fun p _ => by simp [lagWt_comp_equiv e w p]
  · intro cm
    simp only [augBorderMat2s, borderMat2s, Matrix.of_apply, Fin.lastCases_castSucc]
    rw [← e.sum_comp]; exact Finset.sum_congr rfl fun p _ => by simp [lagWt_comp_equiv e w p]

/-- **Theorem 1.24 (`conjd_4s_plus_6`, ALL `s ≥ 1`, i.e., `N = 10, 14, 18, ...`):**
For EVERY `s ≥ 1` and EVERY tournament `L` on `Fin (4 * s + 6)`, the bilinear form `B_{4s+6, L}`
on `P_{4s+1, 2}` is non-degenerate over BOTH `𝔽₂(w₁, ..., w_{4s+6})` AND `ℚ(w₁, ..., w_{4s+6})`! -/
theorem conjd_4s_plus_6 {s : ℕ} (hs : 1 ≤ s) (L : Tournament (Fin (4 * s + 6))) :
    (biformMat L (genNodes (4 * s + 6) (ZMod 2)) (4 * s + 1) 2).det ≠ 0 ∧
    (biformMat L (genNodes (4 * s + 6) ℚ) (4 * s + 1) 2).det ≠ 0 := by
  -- Step 0a: Lemma 1.1 (`source_adjacent_g4_cycle_exists`) gives `(B₁', B₂', B₃, B₄)`!
  rcases source_adjacent_g4_cycle_exists s L with
    ⟨B₁', B₂', B₃, B₄, h12, h13, h14, h23, h24, h34, hcover, hB1_c, hB2_c, hB3_c, hB4_c,
     hg12, hg34, hInd32, hInd41⟩
  -- Step 0b: Lemma 1.2 (`pigeonhole_extract_vstar`) extracts `vstar ∈ B₄`, `r₁ ∈ B₂'`, `r₂ ∈ B₄.erase vstar`, `eD₁, eD₂`, `c3_1, c3_2`!
  rcases pigeonhole_extract_vstar hs L B₁' B₂' B₃ B₄ h12 h14 h23 h34 hB1_c hB2_c hB3_c hB4_c hg12 hg34 hInd32 hInd41 with
    ⟨vstar, hvstar_B4, r₁, hr₁_B2, eD₁, r₂, hr₂_B4v, eD₂, c3_1, c3_2,
     hInd_B1_1, hInd_B1_2, hc1_ne, hc2_ne, hc12_ne, _, _, _, _, hc1_minor, hc2_minor, hc2_eps2⟩
  have hr₂_B4 : r₂ ∈ B₄ := (Finset.mem_erase.mp hr₂_B4v).2
  have hr₂_ne_v : r₂ ≠ vstar := (Finset.mem_erase.mp hr₂_B4v).1
  have hr₁₂ : r₁ ≠ r₂ := fun h => Finset.disjoint_left.mp h24 hr₁_B2 (h ▸ hr₂_B4)
  -- Step 1 setup: Coalesce `D₁ := B₂'.erase r₁` into `r₁` and `D₂ := (B₄.erase vstar).erase r₂` into `r₂` (`m = s + s`)!
  let a : Fin (s + s) → Fin (4 * s + 6) := Fin.addCases (fun c => (eD₁ c).1) (fun c => (eD₂ c).1)
  let tgt : Fin (s + s) → Fin (4 * s + 6) := Fin.addCases (fun _ => r₁) (fun _ => r₂)
  have ha_inj : Function.Injective a := by
    intro i j hij
    induction i using Fin.addCases with
    | left x =>
      induction j using Fin.addCases with
      | left y =>
        simp only [a, Fin.addCases_left] at hij
        exact congrArg (Fin.castAdd s) (eD₁.injective (Subtype.ext hij))
      | right y =>
        simp only [a, Fin.addCases_left, Fin.addCases_right] at hij
        exact absurd (hij ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ y).2).2).2)
          (Finset.disjoint_left.mp h24 (Finset.mem_erase.mp (eD₁ x).2).2)
    | right x =>
      induction j using Fin.addCases with
      | left y =>
        simp only [a, Fin.addCases_left, Fin.addCases_right] at hij
        exact absurd (hij ▸ (Finset.mem_erase.mp (eD₁ y).2).2)
          (Finset.disjoint_right.mp h24 (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ x).2).2).2)
      | right y =>
        simp only [a, Fin.addCases_right] at hij
        exact congrArg (Fin.natAdd s) (eD₂.injective (Subtype.ext hij))
  have hdisj_atgt : ∀ i j : Fin (s + s), a i ≠ tgt j := by
    intro i j
    induction i using Fin.addCases with
    | left x =>
      induction j using Fin.addCases with
      | left _ => simp only [a, tgt, Fin.addCases_left]; exact (Finset.mem_erase.mp (eD₁ x).2).1
      | right _ =>
        simp only [a, tgt, Fin.addCases_left, Fin.addCases_right]
        exact fun h => Finset.disjoint_left.mp h24 (Finset.mem_erase.mp (eD₁ x).2).2 (h ▸ hr₂_B4)
    | right x =>
      induction j using Fin.addCases with
      | left _ =>
        simp only [a, tgt, Fin.addCases_left, Fin.addCases_right]
        exact fun h => Finset.disjoint_right.mp h24 (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ x).2).2).2 (h ▸ hr₁_B2)
      | right _ => simp only [a, tgt, Fin.addCases_right]; exact (Finset.mem_erase.mp (eD₂ x).2).1
  let V_rem := {v : Fin (4 * s + 6) // ∀ i : Fin (s + s), v ≠ a i}
  let L_rem := inducedTournament L (fun v => ∀ i : Fin (s + s), v ≠ a i)
  let r₁' : V_rem := ⟨r₁, fun i => by
    have h := (hdisj_atgt i (Fin.castAdd s ⟨0, hs⟩)).symm
    simp only [tgt, Fin.addCases_left] at h; exact h⟩
  let r₂' : V_rem := ⟨r₂, fun i => by
    have h := (hdisj_atgt i (Fin.natAdd s ⟨0, hs⟩)).symm
    simp only [tgt, Fin.addCases_right] at h; exact h⟩
  have hr₁₂' : r₁' ≠ r₂' := fun h => hr₁₂ (congrArg Subtype.val h)
  let R := {v : V_rem // v ≠ r₁' ∧ v ≠ r₂'}
  let L_R := inducedTournament L_rem (fun v => v ≠ r₁' ∧ v ≠ r₂')
  -- Membership of `B₃, B₁', vstar` in `R`:
  have hB31_R : ∀ v : Fin (4 * s + 6), (v ∈ B₃ ∨ v ∈ B₁') →
      (∀ i : Fin (s + s), v ≠ a i) ∧ v ≠ r₁ ∧ v ≠ r₂ := fun v hv => by
    have hnot2 : v ∉ B₂' := fun h2 => by
      rcases hv with h3 | h1
      · exact Finset.disjoint_right.mp h23 h3 h2
      · exact Finset.disjoint_left.mp h12 h1 h2
    have hnot4 : v ∉ B₄ := fun h4 => by
      rcases hv with h3 | h1
      · exact Finset.disjoint_left.mp h34 h3 h4
      · exact Finset.disjoint_left.mp h14 h1 h4
    refine ⟨fun i => ?_, fun h => hnot2 (h ▸ hr₁_B2), fun h => hnot4 (h ▸ hr₂_B4)⟩
    induction i using Fin.addCases with
    | left x => simp only [a, Fin.addCases_left]; exact fun h => hnot2 (h ▸ (Finset.mem_erase.mp (eD₁ x).2).2)
    | right x => simp only [a, Fin.addCases_right]; exact fun h => hnot4 (h ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ x).2).2).2)
  have hvstar_R_mem : (∀ i : Fin (s + s), vstar ≠ a i) ∧ vstar ≠ r₁ ∧ vstar ≠ r₂ := by
    refine ⟨fun i => ?_, fun h => Finset.disjoint_right.mp h24 hvstar_B4 (h ▸ hr₁_B2), hr₂_ne_v.symm⟩
    induction i using Fin.addCases with
    | left x =>
      simp only [a, Fin.addCases_left]
      exact fun h => Finset.disjoint_right.mp h24 hvstar_B4 (h ▸ (Finset.mem_erase.mp (eD₁ x).2).2)
    | right x =>
      simp only [a, Fin.addCases_right]
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ x).2).2).1.symm
  let vstar_R : R := ⟨⟨vstar, hvstar_R_mem.1⟩, fun h => hvstar_R_mem.2.1 (congrArg Subtype.val h),
    fun h => hvstar_R_mem.2.2 (congrArg Subtype.val h)⟩
  let R' := {q : R // q ≠ vstar_R}
  -- Construct exact equivalence `eSum : (B₃ ⊕ B₁') ≃ R'`!
  have hmem_B31_of_R' : ∀ q : R', q.1.1.1 ∈ B₃ ∨ q.1.1.1 ∈ B₁' := fun q => by
    have huniv : q.1.1.1 ∈ B₁' ∪ B₂' ∪ B₃ ∪ B₄ := by rw [hcover]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp huniv with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12' | h3
      · rcases Finset.mem_union.mp h12' with h1 | h2
        · exact Or.inr h1
        · exfalso
          have hne_r1 : q.1.1.1 ≠ r₁ := fun h => q.1.2.1 (Subtype.ext h)
          let c := eD₁.symm ⟨q.1.1.1, Finset.mem_erase.mpr ⟨hne_r1, h2⟩⟩
          exact q.1.1.2 (Fin.castAdd s c) (by simp [a, c])
      · exact Or.inl h3
    · exfalso
      have hne_v : q.1.1.1 ≠ vstar := fun h => q.2 (Subtype.ext (Subtype.ext h))
      have hne_r2 : q.1.1.1 ≠ r₂ := fun h => q.1.2.2 (Subtype.ext h)
      let c := eD₂.symm ⟨q.1.1.1, Finset.mem_erase.mpr ⟨hne_r2, Finset.mem_erase.mpr ⟨hne_v, h4⟩⟩⟩
      exact q.1.1.2 (Fin.natAdd s c) (by
        simp only [a, Fin.addCases_right, c, Equiv.apply_symm_apply])
  let eSum : (B₃ ⊕ B₁') ≃ R' :=
    { toFun := fun
        | Sum.inl x =>
          have hm := hB31_R x.1 (Or.inl x.2)
          ⟨⟨⟨x.1, hm.1⟩, fun h => hm.2.1 (congrArg Subtype.val h), fun h => hm.2.2 (congrArg Subtype.val h)⟩,
           fun h => Finset.disjoint_left.mp h34 x.2 (congrArg (fun z : R => z.1.1) h ▸ hvstar_B4)⟩
        | Sum.inr y =>
          have hm := hB31_R y.1 (Or.inr y.2)
          ⟨⟨⟨y.1, hm.1⟩, fun h => hm.2.1 (congrArg Subtype.val h), fun h => hm.2.2 (congrArg Subtype.val h)⟩,
           fun h => Finset.disjoint_left.mp h14 y.2 (congrArg (fun z : R => z.1.1) h ▸ hvstar_B4)⟩
      invFun := fun q =>
        if h3 : q.1.1.1 ∈ B₃ then Sum.inl ⟨q.1.1.1, h3⟩
        else Sum.inr ⟨q.1.1.1, (hmem_B31_of_R' q).resolve_left h3⟩
      left_inv := fun
        | Sum.inl x => by simp [x.2]
        | Sum.inr y => by simp [Finset.disjoint_left.mp h13 y.2]
      right_inv := fun q => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        by_cases h3 : q.1.1.1 ∈ B₃ <;> simp [h3] }
  have hcardB3 : Fintype.card B₃ = s + 2 := by simp [hB3_c]
  have hcardB1 : Fintype.card B₁' = s + 1 := by simp [hB1_c]
  have hcardR' : Fintype.card R' = 2 * s + 3 := by
    rw [Fintype.card_congr eSum.symm, Fintype.card_sum, hcardB3, hcardB1]; omega
  have hcardR : Fintype.card R = 2 * s + 4 := by
    have h1 : Fintype.card R' = (Finset.univ.erase vstar_R).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp [Finset.mem_erase]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
    have hpos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨vstar_R⟩
    omega
  -- Define `ind_rem`, `delta_rem`, `E₁`, `E₂`, `h₁`, `h₂`!
  let ind_rem : Fin (s + s) → V_rem → ZMod 2 :=
    fun i q => if q.1 = tgt i then 0 else L.adj q.1 (a i) + L.adj q.1 (tgt i)
  let delta_rem : Fin (s + s) → Fin (s + s) → ZMod 2 :=
    fun i₁ i₂ => if tgt i₁ = tgt i₂ then 0 else
      L.adj (a i₁) (a i₂) + L.adj (a i₁) (tgt i₂) + L.adj (tgt i₁) (a i₂) + L.adj (tgt i₁) (tgt i₂)
  let E₁_R : Fin s → R → ZMod 2 := fun c q => ind_rem (Fin.castAdd s c) q.1
  let E₂_R : Fin s → R → ZMod 2 := fun c q => ind_rem (Fin.natAdd s c) q.1
  let E₁' : Fin s → R' → ZMod 2 := fun c x => E₁_R c x.1
  let E₂' : Fin s → R' → ZMod 2 := fun c x => E₂_R c x.1
  let h₁' : R' → ZMod 2 := fun x => L_R.adj x.1 vstar_R + L_rem.adj x.1.1 r₁'
  let h₂' : R' → ZMod 2 := fun x => L_R.adj x.1 vstar_R + L_rem.adj x.1.1 r₂'
  -- Pull `E₁', E₂', h₁', h₂'` back to `B₃ ⊕ B₁'` along `eSum`:
  let E₁_sum : Fin s → (B₃ ⊕ B₁') → ZMod 2 := fun c p => E₁' c (eSum p)
  let E₂_sum : Fin s → (B₃ ⊕ B₁') → ZMod 2 := fun c p => E₂' c (eSum p)
  let h₁_sum : (B₃ ⊕ B₁') → ZMod 2 := fun p => h₁' (eSum p)
  let h₂_sum : (B₃ ⊕ B₁') → ZMod 2 := fun p => h₂' (eSum p)
  have hE1_inl : ∀ (c : Fin s) (x : B₃), E₁_sum c (Sum.inl x) = L.adj x.1 (eD₁ c).1 + L.adj x.1 r₁ := fun c x => by
    have hne : x.1 ≠ r₁ := (hB31_R x.1 (Or.inl x.2)).2.1
    simp only [E₁_sum, E₁', E₁_R, ind_rem, tgt, a, Fin.addCases_left, eSum, Equiv.coe_fn_mk, if_neg hne]
  have hE1_inr : ∀ (c : Fin s) (y : B₁'), E₁_sum c (Sum.inr y) = L.adj y.1 (eD₁ c).1 + L.adj y.1 r₁ := fun c y => by
    have hne : y.1 ≠ r₁ := (hB31_R y.1 (Or.inr y.2)).2.1
    simp only [E₁_sum, E₁', E₁_R, ind_rem, tgt, a, Fin.addCases_left, eSum, Equiv.coe_fn_mk, if_neg hne]
  have hE2_inl : ∀ (c : Fin s) (x : B₃), E₂_sum c (Sum.inl x) = L.adj x.1 (eD₂ c).1 + L.adj x.1 r₂ := fun c x => by
    have hne : x.1 ≠ r₂ := (hB31_R x.1 (Or.inl x.2)).2.2
    simp only [E₂_sum, E₂', E₂_R, ind_rem, tgt, a, Fin.addCases_right, eSum, Equiv.coe_fn_mk, if_neg hne]
  have hE2_inr : ∀ (c : Fin s) (y : B₁'), E₂_sum c (Sum.inr y) = L.adj y.1 (eD₂ c).1 + L.adj y.1 r₂ := fun c y => by
    have hne : y.1 ≠ r₂ := (hB31_R y.1 (Or.inr y.2)).2.2
    simp only [E₂_sum, E₂', E₂_R, ind_rem, tgt, a, Fin.addCases_right, eSum, Equiv.coe_fn_mk, if_neg hne]
  have hh2_inl : ∀ x : B₃, h₂_sum (Sum.inl x) = L.adj x.1 vstar + L.adj x.1 r₂ := fun x => rfl
  -- Transport `hc1_minor, hc2_minor` to `{y : B₃ // y ≠ x}`:
  let hB3_erase_eq : ∀ (x : B₃), {y : B₃ // y ≠ x} ≃ (B₃.erase x.1 : Finset (Fin (4 * s + 6))) := fun x =>
    { toFun := fun y => ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h => y.2 (Subtype.ext h), y.1.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc1_min' : ∀ (x : B₃) (eB3x : Fin (s + 1) ≃ {y : B₃ // y ≠ x}),
      (augF2Mat eB3x (fun c y => E₁_sum c (Sum.inl y.1))).det = c3_1 x := fun x eB3x => by
    have h := hc1_minor x (eB3x.trans (hB3_erase_eq x))
    convert h using 2; ext i j
    refine Fin.cases (by simp [augF2Mat]) (fun c => by simp [augF2Mat, hE1_inl, hB3_erase_eq]) j
  have hc2_min' : ∀ (x : B₃) (eB3x : Fin (s + 1) ≃ {y : B₃ // y ≠ x}),
      (augF2Mat eB3x (fun c y => E₂_sum c (Sum.inl y.1))).det = c3_2 x := fun x eB3x => by
    have h := hc2_minor x (eB3x.trans (hB3_erase_eq x))
    convert h using 2; ext i j
    refine Fin.cases (by simp [augF2Mat]) (fun c => by simp [augF2Mat, hE2_inl, hB3_erase_eq]) j
  have hInd1_sum : AffColIndep (fun c (y : B₁') => E₁_sum c (Sum.inr y)) := by
    have heq : (fun c (y : B₁') => E₁_sum c (Sum.inr y)) = (fun c (y : B₁') => L.adj y.1 (eD₁ c).1 + L.adj y.1 r₁) := by
      funext c y; exact hE1_inr c y
    rw [heq]; exact hInd_B1_1
  have hInd2_sum : AffColIndep (fun c (y : B₁') => E₂_sum c (Sum.inr y)) := by
    have heq : (fun c (y : B₁') => E₂_sum c (Sum.inr y)) = (fun c (y : B₁') => L.adj y.1 (eD₂ c).1 + L.adj y.1 r₂) := by
      funext c y; exact hE2_inr c y
    rw [heq]; exact hInd_B1_2
  -- Step 5 + Step 4 witness 1: `minorD2s ≠ 0` for `E₁'` (pick `x₁ ∈ B₃` with `c3_1 x₁ = 1` since `c3_1 ≠ 0`)!
  have hwit_D1 : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R' → K), Function.Injective w ∧ minorD2s w s E₁' ≠ 0 := by
    have hex1 : ∃ x₁ : B₃, c3_1 x₁ = 1 := by
      by_contra h0; push Not at h0
      exact hc1_ne (funext fun x => (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ (h0 x))
    rcases hex1 with ⟨x₁, hx₁⟩
    rcases step45_D_witness hs hcardB3 hcardB1 E₁_sum hInd1_sum x₁ (fun e => by rw [hc1_min' x₁ e, hx₁]) with
      ⟨K, _, _, w, hw, hne⟩
    refine ⟨K, inferInstance, inferInstance, w ∘ eSum.symm, hw.comp eSum.symm.injective, ?_⟩
    rw [minorD2s_comp_equiv eSum]; exact hne
  -- Step 5 + Step 4 witness 2: `minorD2s ≠ 0` for `E₂'` (pick `x₂ ∈ B₃` with `c3_2 x₂ = 1` since `c3_2 ≠ 0`)!
  have hwit_D2 : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R' → K), Function.Injective w ∧ minorD2s w s E₂' ≠ 0 := by
    have hex2 : ∃ x₂ : B₃, c3_2 x₂ = 1 := by
      by_contra h0; push Not at h0
      exact hc2_ne (funext fun x => (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ (h0 x))
    rcases hex2 with ⟨x₂, hx₂⟩
    rcases step45_D_witness hs hcardB3 hcardB1 E₂_sum hInd2_sum x₂ (fun e => by rw [hc2_min' x₂ e, hx₂]) with
      ⟨K, _, _, w, hw, hne⟩
    refine ⟨K, inferInstance, inferInstance, w ∘ eSum.symm, hw.comp eSum.symm.injective, ?_⟩
    rw [minorD2s_comp_equiv eSum]; exact hne
  -- Step 5 + Step 4 witness 3: `Ψ = D₂ A₁ + D₁ A₂ ≠ 0` (pick `x_* ∈ B₃` with `c3_2 x_* ε₁ + c3_1 x_* ε₂ = 1`)!
  have hwit_Psi : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R' → K), Function.Injective w ∧
      minorD2s w s E₂' * (augBorderMat2s w s E₁' h₁').det + minorD2s w s E₁' * (augBorderMat2s w s E₂' h₂').det ≠ 0 := by
    let ε₁ : ZMod 2 := ∑ x : B₃, c3_1 x * h₁_sum (Sum.inl x)
    have hε₂_eq : (∑ x : B₃, c3_2 x * h₂_sum (Sum.inl x)) = 1 := by
      simp_rw [hh2_inl]; exact hc2_eps2
    have hex_xs : ∃ xstar : B₃, c3_2 xstar * ε₁ + c3_1 xstar * (∑ x : B₃, c3_2 x * h₂_sum (Sum.inl x)) = 1 := by
      rw [hε₂_eq]
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz2 ε₁ with h0 | h1
      · have hex1 : ∃ x₁ : B₃, c3_1 x₁ = 1 := by
          by_contra hall; push Not at hall
          exact hc1_ne (funext fun x => (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ (hall x))
        rcases hex1 with ⟨x₁, hx₁⟩
        exact ⟨x₁, by simp [h0, hx₁]⟩
      · have hex12 : ∃ x : B₃, c3_1 x ≠ c3_2 x := by
          by_contra hall; push Not at hall; exact hc12_ne (funext hall)
        rcases hex12 with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        rw [h1, mul_one, mul_one]
        have hxor : ∀ a b : ZMod 2, a ≠ b → b + a = 1 := by decide
        exact hxor _ _ hx
    rcases hex_xs with ⟨xstar, hxstar⟩
    rcases step45_Psi_witness hs hcardB3 hcardB1 E₁_sum E₂_sum h₁_sum h₂_sum hInd1_sum hInd2_sum
        c3_1 c3_2 hc1_min' hc2_min' xstar hxstar with ⟨K, _, _, w, hw, hne⟩
    refine ⟨K, inferInstance, inferInstance, w ∘ eSum.symm, hw.comp eSum.symm.injective, ?_⟩
    rw [minorD2s_comp_equiv eSum, minorD2s_comp_equiv eSum,
      augBorderMat2s_det_comp_equiv eSum, augBorderMat2s_det_comp_equiv eSum]; exact hne
  -- Simultaneous `GenField` transport on `R'` (`M = 2s + 3`):
  let eR' : R' ≃ Fin (2 * s + 3) := (Fintype.equivFinOfCardEq hcardR')
  let K0 := GenField (2 * s + 3) (ZMod 2)
  let _ : Field K0 := inferInstance
  let _ : CharP K0 2 := charP_genField_zmod2 (2 * s + 3)
  let w0G : R' → K0 := fun x => genNodes (2 * s + 3) (ZMod 2) (eR' x)
  have hw0G : Function.Injective w0G := (genNodes_injective (2 * s + 3) (ZMod 2)).comp eR'.injective
  have hsim := embed_D_Psi_genField eR' E₁' E₂' h₁' h₂' hwit_D1 hwit_D2 hwit_Psi
  -- Step 3 (`phi_w_vstar_infty`): lift `(D₁, D₂, Ψ)` on `R'` to `(D₁, D₂, Φ)` on `R`!
  rcases phi_w_vstar_infty L_R hs vstar_R hcardR'
      (fun q => L_rem.adj q.1 r₁') (fun q => L_rem.adj q.1 r₂') E₁_R E₂_R
      w0G hw0G hsim.1 hsim.2.1 hsim.2.2 with ⟨wR, hwR_inj, hD1_R, hD2_R, hΦ_R⟩
  -- Step 2 (`two_target_4s6_limit`): lift `(D₁, D₂, Φ)` on `R` to `genBorderedMat` on `V_rem`!
  let α₁ : RatFunc K0 := C0 (genNodes (2 * s + 3) (ZMod 2) ⟨0, by omega⟩)
  let α₂ : RatFunc K0 := C0 (genNodes (2 * s + 3) (ZMod 2) ⟨1, by omega⟩)
  have hα₁ : α₁ ≠ 0 := fun h0 => genNodes_zmod2_ne_zero (2 * s + 3) ⟨0, by omega⟩
    (by have := congrArg eval0 (Subtype.ext h0 : (C0 _ : Reg0 K0) = 0); simpa [eval0_C0] using this)
  have hα₂ : α₂ ≠ 0 := fun h0 => genNodes_zmod2_ne_zero (2 * s + 3) ⟨1, by omega⟩
    (by have := congrArg eval0 (Subtype.ext h0 : (C0 _ : Reg0 K0) = 0); simpa [eval0_C0] using this)
  have hα₁₂ : α₁ ≠ α₂ := fun h => by
    have hev := congrArg eval0 (Subtype.ext h : (C0 _ : Reg0 K0) = C0 _)
    simp only [eval0_C0] at hev
    have := congrArg Fin.val (genNodes_injective (2 * s + 3) (ZMod 2) hev); simp at this
  rcases two_target_4s6_limit L_rem hs r₁' r₂' hr₁₂' hcardR ind_rem
      (fun c => by simp only [ind_rem, tgt, r₁', Fin.addCases_left, ↓reduceIte])
      (fun c => by simp only [ind_rem, tgt, r₂', Fin.addCases_right, ↓reduceIte])
      delta_rem wR hwR_inj α₁ α₂ hα₁ hα₂ hα₁₂ hD1_R hD2_R hΦ_R with ⟨w_rem, hw_rem_inj, hdet_rem⟩
  -- Step 1 (`genBordered_multi_coalesce`): coalesce `m = s + s` vertices to `genBorderedMat` at `k = 0`!
  have hanc_eq : (Fin.addCases (fun _ => r₁') (fun _ => r₂') : Fin (s + s) → V_rem) =
      fun i => ⟨tgt i, fun j => (hdisj_atgt j i).symm⟩ := by
    funext i
    induction i using Fin.addCases with
    | left c => apply Subtype.ext; simp only [tgt, r₁', Fin.addCases_left]
    | right c => apply Subtype.ext; simp only [tgt, r₂', Fin.addCases_right]
  rw [hanc_eq] at hdet_rem
  rcases genBordered_multi_coalesce L (2 * s) 2 (s + s) a tgt ha_inj hdisj_atgt
      ⟨RatFunc (RatFunc K0), inferInstance, inferInstance, w_rem, hw_rem_inj, hdet_rem⟩ with
    ⟨K_fin, _, _, w_fin, hw_fin, hdet_fin⟩
  have hd_eq : 2 * s + (s + s) = 4 * s + 1 - 1 := by omega
  rw [hd_eq, genBorderedMat_k0_det_eq_b3Mat] at hdet_fin
  have hb3 := (b3_gen_and_rat_of_char2_witness L ⟨K_fin, inferInstance, inferInstance, w_fin, hw_fin, hdet_fin⟩).1
  exact biform_nondeg_of_b3_det_ne_zero (by omega) (by omega) (by omega) L hb3

end Theorem124

/-! ### Section 6: Grand-Slam Theorem 1.25 (`e₂ = 2` and `e₁ = 2` for ALL `N ≥ 5`) -/

section GrandSlamThm125

/-- Helper: transport `biformMat` non-degeneracy across `finCongr : Fin N ≃ Fin M` over ANY field `K`. -/
private lemma biformMat_det_ne_zero_of_finCongr {N M e₁ e₂ : ℕ} (hNM : N = M)
    (L : Tournament (Fin N))
    (h : (biformMat
        { adj := fun u v => L.adj ((finCongr hNM).symm u) ((finCongr hNM).symm v)
          irrefl := fun _ => L.irrefl _
          complete := fun _ _ huv => L.complete _ _ (fun h' => huv ((finCongr hNM).symm.injective h')) }
        (genNodes M (ZMod 2)) e₁ e₂).det ≠ 0 ∧
      (biformMat
        { adj := fun u v => L.adj ((finCongr hNM).symm u) ((finCongr hNM).symm v)
          irrefl := fun _ => L.irrefl _
          complete := fun _ _ huv => L.complete _ _ (fun h' => huv ((finCongr hNM).symm.injective h')) }
        (genNodes M ℚ) e₁ e₂).det ≠ 0) :
    (biformMat L (genNodes N (ZMod 2)) e₁ e₂).det ≠ 0 ∧
    (biformMat L (genNodes N ℚ) e₁ e₂).det ≠ 0 := by
  subst hNM; simpa using h

/-- **Grand-Slam Theorem 1.25(a) (`conjd_e2_eq_2_all_N`):**
For **EVERY `N ≥ 5`** and **EVERY `N`-tournament `L`**, the bilinear form `B_{N, L}` on
`P_{N - 5, 2}` (`e₂ = 2`) is non-degenerate over **BOTH `𝔽₂(w₁, ..., w_N)` AND `ℚ(w₁, ..., w_N)`**! -/
theorem conjd_e2_eq_2_all_N {N : ℕ} (hN : 5 ≤ N) (L : Tournament (Fin N)) :
    (biformMat L (genNodes N (ZMod 2)) (N - 5) 2).det ≠ 0 ∧
    (biformMat L (genNodes N ℚ) (N - 5) 2).det ≠ 0 := by
  by_cases h5 : N = 5
  · subst h5; exact conjd_n5_02 L
  by_cases h6 : N = 6
  · subst h6; exact conjd_n6_12 L
  by_cases h7 : N = 7
  · subst h7; exact conjd_n7_22 L
  -- Now `N ≥ 8`: dispatch on `N % 4` across all 4 infinite residue families!
  have hge8 : 8 ≤ N := by omega
  have hmod : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · -- `N = 4s + 8` (`s ≥ 0`) — Theorem 1.22 (`conjd_4s_plus_8`):
    let s := (N - 8) / 4
    have hNM : N = 4 * s + 8 := by omega
    have he1 : N - 5 = 4 * s + 3 := by omega
    rw [he1]
    exact biformMat_det_ne_zero_of_finCongr hNM L (conjd_4s_plus_8 s _)
  · -- `N = 4s + 5` (`s ≥ 1`) — Theorem 1.13 (`conjd_4s_plus_5`):
    let s := (N - 5) / 4
    have hs : 1 ≤ s := by omega
    have hNM : N = 4 * s + 5 := by omega
    have he1 : N - 5 = 4 * s := by omega
    rw [he1]
    exact biformMat_det_ne_zero_of_finCongr hNM L (conjd_4s_plus_5 hs _)
  · -- `N = 4s + 6` (`s ≥ 1`) — Theorem 1.24 (`conjd_4s_plus_6`):
    let s := (N - 6) / 4
    have hs : 1 ≤ s := by omega
    have hNM : N = 4 * s + 6 := by omega
    have he1 : N - 5 = 4 * s + 1 := by omega
    rw [he1]
    exact biformMat_det_ne_zero_of_finCongr hNM L (conjd_4s_plus_6 hs _)
  · -- `N = 4s + 7` (`s ≥ 1`) — Theorem 1.23 (`conjd_4s_plus_7`):
    let s := (N - 7) / 4
    have hs : 1 ≤ s := by omega
    have hNM : N = 4 * s + 7 := by omega
    have he1 : N - 5 = 4 * s + 2 := by omega
    rw [he1]
    exact biformMat_det_ne_zero_of_finCongr hNM L (conjd_4s_plus_7 hs _)

/-- **Grand-Slam Theorem 1.25(b) (`conjd_e1_eq_2_all_N`):**
By exact tournament-reversal duality `(e₁, e₂) ↔ (e₂, e₁)`, for **EVERY `N ≥ 5`** and
**EVERY `N`-tournament `L`**, the bilinear form `B_{N, L}` on `P_{2, N - 5}` (`e₁ = 2`) is
non-degenerate over **BOTH `𝔽₂(w₁, ..., w_N)` AND `ℚ(w₁, ..., w_N)`**! -/
theorem conjd_e1_eq_2_all_N {N : ℕ} (hN : 5 ≤ N) (L : Tournament (Fin N)) :
    (biformMat L (genNodes N (ZMod 2)) 2 (N - 5)).det ≠ 0 ∧
    (biformMat L (genNodes N ℚ) 2 (N - 5)).det ≠ 0 := by
  have h := conjd_e2_eq_2_all_N hN (reverseTournament L)
  exact ⟨(biformMat_det_ne_zero_iff_reverse L _ 2 (N - 5)).mpr h.1,
         (biformMat_det_ne_zero_iff_reverse L _ 2 (N - 5)).mpr h.2⟩

end GrandSlamThm125

end Harborth.Paper2
