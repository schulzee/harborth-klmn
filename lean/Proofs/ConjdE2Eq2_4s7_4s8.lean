/-
# Conjecture D at `e₂ = 2` for All `N = 4s + 8` (`s ≥ 0`) and `N = 4s + 7` (`s ≥ 1`)

Builds on `SeidelAndAsymLimit.lean` (`b3_seidel_invariant`, `det_hankelBorder_exact`,
`codimBdyMat_embed_genField`, `two_target_split_box_limit_asym`) to prove:
1. Shared Codim-2 `w_{v₀} → ∞` Reduction (`codim2_bdy_inf_reduction`).
2. Shared Block-Triangular `t → ∞` Reduction (`block_tri_t_infty_reduction`).
3. **Theorem 1.22 (`conjd_4s_plus_8`, ALL `s ≥ 0`, i.e. `N = 8, 12, 16, 20, ...`):**
   `B_{4s + 8, L}` on `P_{4s + 3, 2}` is non-degenerate over BOTH `𝔽₂(w)` AND `ℚ(w)`.
4. **Lemma 2.1 (`b1_b3_discrepancy_lemma`)**, Codim-4 → Codim-2 `w_{v₀} → ∞` Reduction
   (`codim4_to_codim2_inf_reduction`), and **Theorem 1.23 (`conjd_4s_plus_7`, ALL `s ≥ 1`,
   i.e. `N = 11, 15, 19, 23, ...`):**
   `B_{4s + 7, L}` on `P_{4s + 2, 2}` is non-degenerate over BOTH `𝔽₂(w)` AND `ℚ(w)`.
-/

import SeidelAndAsymLimit

namespace Harborth.Paper2

open scoped BigOperators Matrix

/-! ### Section 1: Shared Codim-2 `w_{v₀} → ∞` Reduction (`codim2_bdy_inf_reduction`) -/

section SharedLimitLemmas

/-- Square `(n₀ + n₁) × (n₀ + n₁)` split Hankel-border matrix on `U`:
rows `0..n₀ + n₁ - 1`, first `n₀` cols `C₀` (shift `0`), last `n₁` cols `C₁` (shift `1`). -/
noncomputable def splitHankelMat {U K : Type*} [Fintype U] [DecidableEq U] [Field K]
    (w : U → K) (n₀ n₁ : ℕ) (C₀ : Fin n₀ → U → ZMod 2) (C₁ : Fin n₁ → U → ZMod 2) :
    Matrix (Fin (n₀ + n₁)) (Fin n₀ ⊕ Fin n₁) K :=
  Matrix.of fun r col =>
    match col with
    | Sum.inl c => ∑ x : U, tourEntry (K := K) (C₀ c x) * lagWt w x * w x ^ r.1
    | Sum.inr c => ∑ x : U, tourEntry (K := K) (C₁ c x) * lagWt w x * w x ^ (r.1 + 1)

/-- Shifted square border matrix `H_d` (`d × d`) produced by `codim2_bdy_inf_reduction`:
rows `0..d-1`, first `d - 1` cols `(E_col, sh_col)`, last col `(last_col, shift 0)`. -/
noncomputable def codim2LimitMat {U' K : Type*} [Fintype U'] [DecidableEq U'] [Field K]
    (w0 : U' → K) (d : ℕ) (E_col : Fin (d - 1) → U' → ZMod 2) (sh_col : Fin (d - 1) → ℕ)
    (last_col : U' → ZMod 2) :
    Matrix (Fin d) (Fin (d - 1) ⊕ Unit) K :=
  Matrix.of fun r col =>
    match col with
    | Sum.inl c => ∑ x : U', tourEntry (K := K) (E_col c x) * lagWt w0 x * w0 x ^ (r.1 + sh_col c)
    | Sum.inr () => ∑ x : U', tourEntry (K := K) (last_col x) * lagWt w0 x * w0 x ^ r.1

/-- Helper: `t^a * (t^b)⁻¹ = t^(a - b)` in `RatFunc K` whenever `b ≤ a`. -/
lemma ratFuncX_pow_mul_inv {K : Type*} [Field K] {a b : ℕ} (hba : b ≤ a) :
    (RatFunc.X (K := K)) ^ a * ((RatFunc.X (K := K)) ^ b)⁻¹ = (RatFunc.X (K := K)) ^ (a - b) := by
  have hsplit : (RatFunc.X (K := K)) ^ a = (RatFunc.X (K := K)) ^ (a - b) * (RatFunc.X (K := K)) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hba]
  rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero b RatFunc.X_ne_zero), mul_one]

/-- Helper: in char 2, for `U'` with `b + 1 < |U'|` and `v₀ ∉ U'`,
`∑_{y ∈ U'} L_{v₀, y} λ_y w_y^b = ∑_{y ∈ U'} L_{y, v₀} λ_y w_y^b`. -/
lemma sum_tour_flip_eq {U K : Type*} [Fintype U] [DecidableEq U] [Field K] [CharP K 2]
    (L : Tournament U) (v₀ : U) {w0 : {x : U // x ≠ v₀} → K} (hw0 : Function.Injective w0)
    {b : ℕ} (hb : b + 1 < Fintype.card {x : U // x ≠ v₀}) :
    (∑ y : {x : U // x ≠ v₀}, tourEntry (K := K) (L.adj v₀ y.1) * lagWt w0 y * w0 y ^ b) =
      ∑ y : {x : U // x ≠ v₀}, tourEntry (K := K) (L.adj y.1 v₀) * lagWt w0 y * w0 y ^ b := by
  have hcomp : ∀ y : {x : U // x ≠ v₀},
      tourEntry (K := K) (L.adj v₀ y.1) = tourEntry (K := K) (L.adj y.1 v₀) + 1 := fun y => by
    have hc := L.complete v₀ y.1 y.2.symm
    have h1 : L.adj v₀ y.1 = L.adj y.1 v₀ + 1 := by
      generalize L.adj v₀ y.1 = a at hc ⊢; generalize L.adj y.1 v₀ = c at hc ⊢
      revert a c hc; decide
    rw [h1, tourEntry_add, tourEntry_one]
  simp_rw [hcomp, add_mul, one_mul, Finset.sum_add_distrib]
  rw [lagWt_sum_pow_zero hw0 hb, add_zero]

set_option maxHeartbeats 600000 in
/-- **Shared Codim-2 `w_{v₀} = t⁻⁴ → ∞` Limit (`codim2_bdy_inf_reduction`):**
Covers BOTH Theorem 1.22 Step 3 (`d = 2s + 1, |U| = 2s + 5`) AND Theorem 1.23 Step 4
(`d = 2s, |U| = 2s + 4`)!
On `|U| = d + 4` (`d ≥ 1`) with `v₀ : U`, `U' := {x : U // x ≠ v₀}` (`|U'| = d + 3`),
and `d - 1` border cols `(E_col, sh_col)` with `sh_col c ≤ 1`:
if the `d × d` limit matrix `codim2LimitMat w0 d E_col' sh_col (fun x => L.adj x.1 v₀ + bdy x.1)`
has nonzero determinant, then specializing `w v₀ = t⁻⁴`, `w x = C0 (w0 x)` gives
`(codimBdyMat L w bdy d (d - 1) E_col sh_col).det ≠ 0`! -/
theorem codim2_bdy_inf_reduction {U K : Type} [Fintype U] [DecidableEq U] [Field K] [CharP K 2]
    (L : Tournament U) (bdy : U → ZMod 2) {d : ℕ} (_hd : 1 ≤ d)
    (v₀ : U) (hcardU' : Fintype.card {x : U // x ≠ v₀} = d + 3)
    (E_col : Fin (d - 1) → U → ZMod 2) (sh_col : Fin (d - 1) → ℕ)
    (hsh : ∀ c : Fin (d - 1), sh_col c ≤ 1)
    (w0 : {x : U // x ≠ v₀} → K) (hw0 : Function.Injective w0)
    (eHd : (Fin (d - 1) ⊕ Unit) ≃ Fin d)
    (hHd : ((codim2LimitMat w0 d (fun c x => E_col c x.1) sh_col
      (fun x => L.adj x.1 v₀ + bdy x.1)).reindex (Equiv.refl _) eHd).det ≠ 0) :
    ∃ w : U → RatFunc K, Function.Injective w ∧
      (codimBdyMat L w bdy d (d - 1) E_col sh_col).det ≠ 0 := by
  let U' := {x : U // x ≠ v₀}
  let t : RatFunc K := RatFunc.X
  have ht_ne : t ≠ 0 := RatFunc.X_ne_zero
  have hteC : ∀ b : ZMod 2, (C0 (tourEntry (K := K) b) : RatFunc K) = tourEntry (K := RatFunc K) b :=
    fun b => by rw [C0_val, tourEntry_map]
  have hC0_add : ∀ a b : K, C0 (a + b) = C0 a + C0 b := fun a b => Subtype.ext (by simp [C0_val, map_add])
  have hC0_mul : ∀ a b : K, C0 (a * b) = C0 a * C0 b := fun a b => Subtype.ext (by simp [C0_val, map_mul])
  have hC0_pow : ∀ (a : K) (n : ℕ), C0 (a ^ n) = C0 a ^ n := fun a n => Subtype.ext (by simp [C0_val, map_pow])
  -- Specialize `w v₀ = (t^4)⁻¹`, `w x = C0 (w0 x)`:
  let w : U → RatFunc K := fun v => if hv : v = v₀ then (t ^ 4)⁻¹ else C0 (w0 ⟨v, hv⟩)
  have hw_v₀ : w v₀ = (t ^ 4)⁻¹ := by simp [w]
  have hw_U' : ∀ x : U', w x.1 = (C0 (w0 x) : RatFunc K) := fun x => by simp [w, x.2]
  have hw_inj : Function.Injective w := by
    intro x y hxy
    have hnot : ∀ c : K, (t ^ 4)⁻¹ ≠ (C0 c : RatFunc K) := fun c h => by
      have h1 : (C0 c * eps0 ^ 4 : Reg0 K) = 1 := by
        apply Subtype.ext; change (C0 c : RatFunc K) * t ^ 4 = 1
        rw [← h, inv_mul_cancel₀ (pow_ne_zero 4 ht_ne)]
      have hev := congrArg eval0 h1
      simp only [map_mul, map_pow, map_one, eval0_C0, eval0_eps0, zero_pow (by decide : 4 ≠ 0), mul_zero] at hev
      exact zero_ne_one hev
    by_cases hx : x = v₀ <;> by_cases hy : y = v₀
    · rw [hx, hy]
    · rw [hx, hw_v₀, hw_U' ⟨y, hy⟩] at hxy; exact absurd hxy (hnot _)
    · rw [hy, hw_v₀, hw_U' ⟨x, hx⟩] at hxy; exact absurd hxy.symm (hnot _)
    · rw [hw_U' ⟨x, hx⟩, hw_U' ⟨y, hy⟩] at hxy
      have hev := congrArg eval0 (Subtype.ext hxy : (C0 (w0 ⟨x, hx⟩) : Reg0 K) = C0 (w0 ⟨y, hy⟩))
      simp only [eval0_C0] at hev; exact congrArg Subtype.val (hw0 hev)
  refine ⟨w, hw_inj, ?_⟩
  -- `Reg0 K` factorizations for `w x + w v₀`, `lagWt w x`, `lagWt w v₀`:
  let f : U' → Reg0 K := fun x => 1 + eps0 ^ 4 * C0 (w0 x)
  have hf_ev : ∀ x : U', eval0 (f x) = 1 := fun x => by simp [f]
  have hf_ne : ∀ x : U', eval0 (f x) ≠ 0 := fun x => by rw [hf_ev]; exact one_ne_zero
  have hx_v₀ : ∀ x : U', w x.1 + w v₀ = (f x : RatFunc K) * (t ^ 4)⁻¹ := fun x => by
    rw [hw_U' x, hw_v₀]
    simp only [f, Subring.coe_add, OneMemClass.coe_one, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val]
    have hmul : (t : RatFunc K) ^ 4 * (t ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 ht_ne)
    change (C0 (w0 x) : RatFunc K) + (t ^ 4)⁻¹ = (1 + t ^ 4 * C0 (w0 x)) * (t ^ 4)⁻¹
    calc
      (C0 (w0 x) : RatFunc K) + (t ^ 4)⁻¹ = (t ^ 4)⁻¹ + (t ^ 4 * (t ^ 4)⁻¹) * C0 (w0 x) := by rw [hmul]; ring
      _ = _ := by ring
  let lagU' : U' → Reg0 K := fun x => C0 (lagWt w0 x) * invReg0 (f x) (hf_ne x)
  let lagV₀ : Reg0 K := ∏ y : U', invReg0 (f y) (hf_ne y)
  have hlagU'_ev : ∀ x : U', eval0 (lagU' x) = lagWt w0 x := fun x => by simp [lagU', hf_ev]
  have hlagV₀_ev : eval0 lagV₀ = 1 := by simp [lagV₀, hf_ev]
  have hlag_U' : ∀ x : U', lagWt w x.1 = t ^ 4 * (lagU' x : RatFunc K) := fun x => by
    unfold lagWt
    have hv_mem : v₀ ∈ (Finset.univ : Finset U).erase x.1 := Finset.mem_erase.mpr ⟨x.2.symm, Finset.mem_univ v₀⟩
    rw [← Finset.mul_prod_erase _ _ hv_mem]
    have hrest : (∏ y ∈ ((Finset.univ : Finset U).erase x.1).erase v₀, (w x.1 - w y)) =
        (C0 (∏ y ∈ (Finset.univ : Finset U').erase x, (w0 x - w0 y)) : RatFunc K) := by
      rw [C0_val, map_prod]
      refine Finset.prod_bij (fun y hy => ⟨y, (Finset.mem_erase.mp hy).1⟩)
        (fun y hy => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y hy => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
        (fun y hy => by
          have hyv : y ≠ v₀ := (Finset.mem_erase.mp hy).1
          rw [hw_U' x, hw_U' ⟨y, hyv⟩, C0_val, C0_val, ← map_sub])
    rw [hrest, char2_sub_eq_add (w x.1) (w v₀), hx_v₀ x]
    simp only [lagU', lagWt, Subring.coe_mul, invReg0_val, C0_val, map_inv₀]
    rw [mul_inv, mul_inv, inv_inv]; ring
  have hlag_v₀ : lagWt w v₀ = t ^ (4 * (d + 3)) * (lagV₀ : RatFunc K) := by
    unfold lagWt
    have hrest : (∏ y ∈ (Finset.univ : Finset U).erase v₀, (w v₀ - w y)) =
        ∏ y : U', ((f y : RatFunc K) * (t ^ 4)⁻¹) := by
      symm
      refine Finset.prod_bij (fun y _ => y.1)
        (fun y _ => Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
        (fun y _ => by rw [char2_sub_eq_add, add_comm, hx_v₀ y])
    rw [hrest, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardU', inv_pow, ← pow_mul]
    simp only [lagV₀, SubmonoidClass.coe_finsetProd, invReg0_val]
    rw [mul_inv, inv_inv, Finset.prod_inv_distrib]; ring
  -- Diagonal scaling `S`: `inl a` (`a < d`) ↦ `(t^3)⁻¹`, `inl d` ↦ `t⁻¹`, `inr c` ↦ `t⁻¹`:
  let Q := codimBdyMat L w bdy d (d - 1) E_col sh_col
  let sc : Fin (d + 1) ⊕ Fin (d - 1) → RatFunc K := fun
    | Sum.inl a => if a.1 < d then (t ^ 3)⁻¹ else t⁻¹
    | Sum.inr _ => t⁻¹
  let S : Matrix (Fin (d + 1) ⊕ Fin (d - 1)) (Fin (d + 1) ⊕ Fin (d - 1)) (RatFunc K) := Matrix.diagonal sc
  have hSQS : ∀ i j, (S * Q * S) i j = sc i * sc j * Q i j := fun i j => by
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  -- Target `eval0` limit matrix:
  let L_lim : Matrix (Fin (d + 1) ⊕ Fin (d - 1)) (Fin (d + 1) ⊕ Fin (d - 1)) K :=
    Matrix.of fun i j =>
      match i, j with
      | Sum.inl a, Sum.inl b =>
          if a.1 < d ∧ b.1 = d then
            ∑ x : U', tourEntry (K := K) (L.adj x.1 v₀ + bdy x.1) * lagWt w0 x * w0 x ^ a.1
          else if a.1 = d ∧ b.1 < d then
            ∑ y : U', tourEntry (K := K) (L.adj y.1 v₀ + bdy y.1) * lagWt w0 y * w0 y ^ b.1
          else 0
      | Sum.inl r, Sum.inr c =>
          if r.1 < d then
            ∑ x : U', tourEntry (K := K) (E_col c x.1) * lagWt w0 x * w0 x ^ (r.1 + sh_col c)
          else 0
      | Sum.inr c, Sum.inl r =>
          if r.1 < d then
            ∑ x : U', tourEntry (K := K) (E_col c x.1) * lagWt w0 x * w0 x ^ (r.1 + sh_col c)
          else 0
      | Sum.inr _, Sum.inr _ => 0
  -- Helper for `genBorderColMat` entry scaled by `(t^k)⁻¹` (`k ∈ {2, 4}`):
  have hbdr_reg : ∀ (r : Fin (d + 1)) (c : Fin (d - 1)),
      ∃ z : Reg0 K, eval0 z = L_lim (Sum.inl r) (Sum.inr c) ∧
        (z : RatFunc K) = sc (Sum.inl r) * sc (Sum.inr c) * genBorderColMat w d (d - 1) E_col sh_col r c := by
    intro r c
    have hshc : sh_col c ≤ 1 := hsh c
    unfold genBorderColMat; simp only [Matrix.of_apply]
    rw [sum_split_a v₀]
    by_cases hr : r.1 < d
    · have hsc : sc (Sum.inl r) * sc (Sum.inr c) = (t ^ 4)⁻¹ := by
        simp only [sc, if_pos hr]; rw [← mul_inv]; congr 1
      rw [hsc, mul_add]
      let ex0 := 4 * (d + 3) - 4 * (r.1 + sh_col c) - 4
      have hex0 : 1 ≤ ex0 := by omega
      let reg0 : Reg0 K := eps0 ^ ex0 * C0 (tourEntry (K := K) (E_col c v₀)) * lagV₀
      have hreg0 : (reg0 : RatFunc K) = (t ^ 4)⁻¹ * (tourEntry (K := RatFunc K) (E_col c v₀) * lagWt w v₀ * w v₀ ^ (r.1 + sh_col c)) := by
        rw [hlag_v₀, hw_v₀, inv_pow, ← pow_mul]
        simp only [reg0, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
        have hpow : (t ^ 4)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * (r.1 + sh_col c)))⁻¹ = t ^ ex0 := by
          have hinv : (t ^ 4)⁻¹ * (t ^ (4 * (r.1 + sh_col c)))⁻¹ = (t ^ (4 + 4 * (r.1 + sh_col c)))⁻¹ := by
            rw [← mul_inv, ← pow_add]
          calc
            (t ^ 4)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * (r.1 + sh_col c)))⁻¹
              = t ^ (4 * (d + 3)) * ((t ^ 4)⁻¹ * (t ^ (4 * (r.1 + sh_col c)))⁻¹) := by ring
            _ = t ^ (4 * (d + 3)) * (t ^ (4 + 4 * (r.1 + sh_col c)))⁻¹ := by rw [hinv]
            _ = t ^ (4 * (d + 3) - (4 + 4 * (r.1 + sh_col c))) := ratFuncX_pow_mul_inv (by omega)
            _ = t ^ ex0 := by congr 1; omega
        calc
          t ^ ex0 * tourEntry (K := RatFunc K) (E_col c v₀) * (lagV₀ : RatFunc K)
            = ((t ^ 4)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * (r.1 + sh_col c)))⁻¹) *
                (tourEntry (K := RatFunc K) (E_col c v₀) * (lagV₀ : RatFunc K)) := by rw [hpow]; ring
          _ = _ := by ring
      let regX : U' → Reg0 K := fun x => C0 (tourEntry (K := K) (E_col c x.1)) * lagU' x * C0 (w0 x) ^ (r.1 + sh_col c)
      have hregX : ∀ x : U', (regX x : RatFunc K) =
          (t ^ 4)⁻¹ * (tourEntry (K := RatFunc K) (E_col c x.1) * lagWt w x.1 * w x.1 ^ (r.1 + sh_col c)) := fun x => by
        rw [hlag_U' x, hw_U' x]
        simp only [regX, Subring.coe_mul, SubmonoidClass.coe_pow, hteC]
        calc
          _ = ((t ^ 4)⁻¹ * t ^ 4) * (tourEntry (K := RatFunc K) (E_col c x.1) * (lagU' x : RatFunc K) *
                (C0 (w0 x)) ^ (r.1 + sh_col c)) := by rw [inv_mul_cancel₀ (pow_ne_zero 4 ht_ne), one_mul]
          _ = _ := by ring
      refine ⟨reg0 + ∑ x : U', regX x, ?_, ?_⟩
      · simp only [map_add, map_sum, reg0, map_mul, map_pow, eval0_eps0, zero_pow (by omega : ex0 ≠ 0),
          zero_mul, zero_add, regX, eval0_C0, hlagU'_ev, L_lim, Matrix.of_apply, if_pos hr]
      · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, hreg0, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun x _ => hregX x
    · have hsc : sc (Sum.inl r) * sc (Sum.inr c) = (t ^ 2)⁻¹ := by
        simp only [sc, if_neg hr]; rw [← mul_inv, sq]
      rw [hsc, mul_add]
      have hrd : r.1 = d := by have := r.2; omega
      let ex0 := 4 * (d + 3) - 4 * (r.1 + sh_col c) - 2
      have hex0 : 1 ≤ ex0 := by omega
      let reg0 : Reg0 K := eps0 ^ ex0 * C0 (tourEntry (K := K) (E_col c v₀)) * lagV₀
      have hreg0 : (reg0 : RatFunc K) = (t ^ 2)⁻¹ * (tourEntry (K := RatFunc K) (E_col c v₀) * lagWt w v₀ * w v₀ ^ (r.1 + sh_col c)) := by
        rw [hlag_v₀, hw_v₀, inv_pow, ← pow_mul]
        simp only [reg0, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
        have hpow : (t ^ 2)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * (r.1 + sh_col c)))⁻¹ = t ^ ex0 := by
          have hinv : (t ^ 2)⁻¹ * (t ^ (4 * (r.1 + sh_col c)))⁻¹ = (t ^ (2 + 4 * (r.1 + sh_col c)))⁻¹ := by
            rw [← mul_inv, ← pow_add]
          calc
            (t ^ 2)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * (r.1 + sh_col c)))⁻¹
              = t ^ (4 * (d + 3)) * ((t ^ 2)⁻¹ * (t ^ (4 * (r.1 + sh_col c)))⁻¹) := by ring
            _ = t ^ (4 * (d + 3)) * (t ^ (2 + 4 * (r.1 + sh_col c)))⁻¹ := by rw [hinv]
            _ = t ^ (4 * (d + 3) - (2 + 4 * (r.1 + sh_col c))) := ratFuncX_pow_mul_inv (by omega)
            _ = t ^ ex0 := by congr 1; omega
        calc
          t ^ ex0 * tourEntry (K := RatFunc K) (E_col c v₀) * (lagV₀ : RatFunc K)
            = ((t ^ 2)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * (r.1 + sh_col c)))⁻¹) *
                (tourEntry (K := RatFunc K) (E_col c v₀) * (lagV₀ : RatFunc K)) := by rw [hpow]; ring
          _ = _ := by ring
      let regX : U' → Reg0 K := fun x => eps0 ^ 2 * C0 (tourEntry (K := K) (E_col c x.1)) * lagU' x * C0 (w0 x) ^ (r.1 + sh_col c)
      have hregX : ∀ x : U', (regX x : RatFunc K) =
          (t ^ 2)⁻¹ * (tourEntry (K := RatFunc K) (E_col c x.1) * lagWt w x.1 * w x.1 ^ (r.1 + sh_col c)) := fun x => by
        rw [hlag_U' x, hw_U' x]
        simp only [regX, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
        have hpow : (t ^ 2)⁻¹ * t ^ 4 = t ^ 2 := by rw [mul_comm]; exact ratFuncX_pow_mul_inv (by omega)
        calc
          t ^ 2 * tourEntry (K := RatFunc K) (E_col c x.1) * (lagU' x : RatFunc K) * (C0 (w0 x)) ^ (r.1 + sh_col c)
            = ((t ^ 2)⁻¹ * t ^ 4) * (tourEntry (K := RatFunc K) (E_col c x.1) * (lagU' x : RatFunc K) *
                (C0 (w0 x)) ^ (r.1 + sh_col c)) := by rw [hpow]; ring
          _ = _ := by ring
      refine ⟨reg0 + ∑ x : U', regX x, ?_, ?_⟩
      · simp only [map_add, map_sum, reg0, regX, map_mul, map_pow, eval0_eps0,
          zero_pow (by omega : ex0 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add,
          Finset.sum_const_zero, L_lim, Matrix.of_apply, if_neg hr]
      · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, hreg0, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun x _ => hregX x
  -- Helper for `bdyBoxMat` entry `(a, b)` scaled by `sc (inl a) * sc (inl b)`:
  have hbox_reg : ∀ (a b : Fin (d + 1)),
      ∃ z : Reg0 K, eval0 z = L_lim (Sum.inl a) (Sum.inl b) ∧
        (z : RatFunc K) = sc (Sum.inl a) * sc (Sum.inl b) * bdyBoxMat L w bdy d a b := by
    intro a b
    -- Express `sc (inl a) * sc (inl b) = (t^e)⁻¹` where `e = (if a < d then 3 else 1) + (if b < d then 3 else 1)`!
    let ea := if a.1 < d then 3 else 1
    let eb := if b.1 < d then 3 else 1
    let e := ea + eb
    have hsc_e : sc (Sum.inl a) * sc (Sum.inl b) = (t ^ e)⁻¹ := by
      have hsa : sc (Sum.inl a) = (t ^ ea)⁻¹ := by by_cases ha : a.1 < d <;> simp [sc, ea, ha]
      have hsb : sc (Sum.inl b) = (t ^ eb)⁻¹ := by by_cases hb : b.1 < d <;> simp [sc, eb, hb]
      rw [hsa, hsb, ← mul_inv, ← pow_add]
    rw [hsc_e]
    unfold bdyBoxMat; simp only [Matrix.of_apply]
    -- Split double sum into `(U', U')`, `(U', v₀)`, `(v₀, U')` (diagonal `(v₀, v₀)` is 0):
    let T : U → U → RatFunc K := fun x y =>
      tourEntry (K := RatFunc K) (L.adj x y) * lagWt w x * lagWt w y *
        (w x + w y) ^ 3 * w x ^ a.1 * w y ^ b.1
    have hT00 : T v₀ v₀ = 0 := by simp [T, L.irrefl, tourEntry_zero]
    have hsum_T : (∑ x : U, ∑ y : U, T x y) =
        (∑ x : U', ∑ y : U', T x.1 y.1) + (∑ x : U', T x.1 v₀) + (∑ y : U', T v₀ y.1) := by
      rw [sum_split_a v₀ (fun x => ∑ y : U, T x y), sum_split_a v₀ (fun y => T v₀ y), hT00, zero_add]
      have hU' : (∑ x : U', ∑ y : U, T x.1 y) = (∑ x : U', T x.1 v₀) + ∑ x : U', ∑ y : U', T x.1 y.1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => sum_split_a v₀ (fun y => T x.1 y)
      rw [hU']; ring
    -- Part 1: `(U', U')`: `t^(8 - e)` (`e ≤ 6`, so `8 - e ≥ 2 > 0` → always `0`!)
    have he_le6 : e ≤ 6 := by simp only [e, ea, eb]; split_ifs <;> omega
    let regUU : U' → U' → Reg0 K := fun x y =>
      eps0 ^ (8 - e) * C0 (tourEntry (K := K) (L.adj x.1 y.1) * (w0 x + w0 y) ^ 3 * w0 x ^ a.1 * w0 y ^ b.1) *
        lagU' x * lagU' y
    have hregUU : ∀ x y : U', (regUU x y : RatFunc K) = (t ^ e)⁻¹ * T x.1 y.1 := fun x y => by
      dsimp only [T]; rw [hlag_U' x, hlag_U' y, hw_U' x, hw_U' y]
      simp only [regUU, hC0_mul, hC0_pow, hC0_add, Subring.coe_mul, Subring.coe_add,
        SubmonoidClass.coe_pow, eps0_val, hteC]
      have hpow : (t ^ e)⁻¹ * t ^ 4 * t ^ 4 = t ^ (8 - e) := by
        calc
          (t ^ e)⁻¹ * t ^ 4 * t ^ 4 = t ^ 8 * (t ^ e)⁻¹ := by ring
          _ = t ^ (8 - e) := ratFuncX_pow_mul_inv (by omega)
      calc
        t ^ (8 - e) * (tourEntry (K := RatFunc K) (L.adj x.1 y.1) * ((C0 (w0 x) : RatFunc K) + C0 (w0 y)) ^ 3 *
            (C0 (w0 x)) ^ a.1 * (C0 (w0 y)) ^ b.1) * lagU' x * lagU' y
          = ((t ^ e)⁻¹ * t ^ 4 * t ^ 4) * (tourEntry (K := RatFunc K) (L.adj x.1 y.1) *
              ((C0 (w0 x) : RatFunc K) + C0 (w0 y)) ^ 3 * (C0 (w0 x)) ^ a.1 * (C0 (w0 y)) ^ b.1 *
              lagU' x * lagU' y) := by rw [hpow]; ring
        _ = _ := by ring
    -- Part 2: `(x, v₀)`: `t^(4(d + 1 - b) - e)`, which is `0` unless `a < d ∧ b = d` (`e = 4, 4(1) - 4 = 0`)!
    let exXv := 4 * (d + 1 - b.1) - e
    have hexXv_ge : e ≤ 4 * (d + 1 - b.1) := by
      have := b.2; simp only [e, ea, eb]; split_ifs <;> omega
    let regXv : U' → Reg0 K := fun x =>
      eps0 ^ exXv * C0 (tourEntry (K := K) (L.adj x.1 v₀)) * lagU' x * lagV₀ * f x ^ 3 * C0 (w0 x) ^ a.1
    have hregXv : ∀ x : U', (regXv x : RatFunc K) = (t ^ e)⁻¹ * T x.1 v₀ := fun x => by
      dsimp only [T]; rw [hlag_U' x, hlag_v₀, hx_v₀ x, hw_U' x, hw_v₀, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
      simp only [regXv, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
      have hb_le : b.1 ≤ d := by have := b.2; omega
      have hpow : (t ^ e)⁻¹ * t ^ 4 * t ^ (4 * (d + 3)) * (t ^ (4 * 3))⁻¹ * (t ^ (4 * b.1))⁻¹ = t ^ exXv := by
        have hinv : (t ^ e)⁻¹ * (t ^ (4 * 3))⁻¹ * (t ^ (4 * b.1))⁻¹ = (t ^ (e + 12 + 4 * b.1))⁻¹ := by
          rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
        calc
          (t ^ e)⁻¹ * t ^ 4 * t ^ (4 * (d + 3)) * (t ^ (4 * 3))⁻¹ * (t ^ (4 * b.1))⁻¹
            = t ^ (4 + 4 * (d + 3)) * ((t ^ e)⁻¹ * (t ^ (4 * 3))⁻¹ * (t ^ (4 * b.1))⁻¹) := by rw [pow_add]; ring
          _ = t ^ (4 + 4 * (d + 3)) * (t ^ (e + 12 + 4 * b.1))⁻¹ := by rw [hinv]
          _ = t ^ (4 + 4 * (d + 3) - (e + 12 + 4 * b.1)) := ratFuncX_pow_mul_inv (by omega)
          _ = t ^ exXv := by congr 1; omega
      calc
        t ^ exXv * tourEntry (K := RatFunc K) (L.adj x.1 v₀) * (lagU' x : RatFunc K) * lagV₀ * (f x) ^ 3 * (C0 (w0 x)) ^ a.1
          = ((t ^ e)⁻¹ * t ^ 4 * t ^ (4 * (d + 3)) * (t ^ (4 * 3))⁻¹ * (t ^ (4 * b.1))⁻¹) *
              (tourEntry (K := RatFunc K) (L.adj x.1 v₀) * (lagU' x : RatFunc K) * lagV₀ * (f x) ^ 3 * (C0 (w0 x)) ^ a.1) := by
            rw [hpow]; ring
        _ = _ := by ring
    -- Part 3: `(v₀, y)`: `t^(4(d + 1 - a) - e)`, which is `0` unless `a = d ∧ b < d` (`e = 4, 4(1) - 4 = 0`)!
    let exVy := 4 * (d + 1 - a.1) - e
    have hexVy_ge : e ≤ 4 * (d + 1 - a.1) := by
      have := a.2; simp only [e, ea, eb]; split_ifs <;> omega
    let regVy : U' → Reg0 K := fun y =>
      eps0 ^ exVy * C0 (tourEntry (K := K) (L.adj v₀ y.1)) * lagV₀ * lagU' y * f y ^ 3 * C0 (w0 y) ^ b.1
    have hregVy : ∀ y : U', (regVy y : RatFunc K) = (t ^ e)⁻¹ * T v₀ y.1 := fun y => by
      dsimp only [T]; rw [hlag_U' y, hlag_v₀, add_comm (w v₀) (w y.1), hx_v₀ y, hw_U' y, hw_v₀, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
      simp only [regVy, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
      have ha_le : a.1 ≤ d := by have := a.2; omega
      have hpow : (t ^ e)⁻¹ * t ^ (4 * (d + 3)) * t ^ 4 * (t ^ (4 * 3))⁻¹ * (t ^ (4 * a.1))⁻¹ = t ^ exVy := by
        have hinv : (t ^ e)⁻¹ * (t ^ (4 * 3))⁻¹ * (t ^ (4 * a.1))⁻¹ = (t ^ (e + 12 + 4 * a.1))⁻¹ := by
          rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
        calc
          (t ^ e)⁻¹ * t ^ (4 * (d + 3)) * t ^ 4 * (t ^ (4 * 3))⁻¹ * (t ^ (4 * a.1))⁻¹
            = t ^ (4 * (d + 3) + 4) * ((t ^ e)⁻¹ * (t ^ (4 * 3))⁻¹ * (t ^ (4 * a.1))⁻¹) := by rw [pow_add]; ring
          _ = t ^ (4 * (d + 3) + 4) * (t ^ (e + 12 + 4 * a.1))⁻¹ := by rw [hinv]
          _ = t ^ (4 * (d + 3) + 4 - (e + 12 + 4 * a.1)) := ratFuncX_pow_mul_inv (by omega)
          _ = t ^ exVy := by congr 1; omega
      calc
        t ^ exVy * tourEntry (K := RatFunc K) (L.adj v₀ y.1) * (lagV₀ : RatFunc K) * lagU' y * (f y) ^ 3 * (C0 (w0 y)) ^ b.1
          = ((t ^ e)⁻¹ * t ^ (4 * (d + 3)) * t ^ 4 * (t ^ (4 * 3))⁻¹ * (t ^ (4 * a.1))⁻¹) *
              (tourEntry (K := RatFunc K) (L.adj v₀ y.1) * (lagV₀ : RatFunc K) * lagU' y * (f y) ^ 3 * (C0 (w0 y)) ^ b.1) := by
            rw [hpow]; ring
        _ = _ := by ring
    -- Part 4: Boundary terms (`b.1 = d` and `a.1 = d`, cancelling identically if both `= d`!):
    have hbdy_reg : ∃ rB : Reg0 K,
        eval0 rB = (if a.1 < d ∧ b.1 = d then ∑ x : U', tourEntry (K := K) (bdy x.1) * lagWt w0 x * w0 x ^ a.1
          else if a.1 = d ∧ b.1 < d then ∑ y : U', tourEntry (K := K) (bdy y.1) * lagWt w0 y * w0 y ^ b.1 else 0) ∧
        (rB : RatFunc K) = (t ^ e)⁻¹ *
          ((if b.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ a.1 else 0) +
           (if a.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ b.1 else 0)) := by
      by_cases h1 : a.1 < d ∧ b.1 = d
      · have hane : a.1 ≠ d := by omega
        have he4 : e = 4 := by simp [e, ea, eb, h1.1, h1.2]
        rw [if_pos h1.2, if_neg hane, add_zero, he4, sum_split_a v₀]
        let ex0 := 4 * (d + 3) - 4 * a.1 - 4
        have hex0 : 1 ≤ ex0 := by omega
        let r0 : Reg0 K := eps0 ^ ex0 * C0 (tourEntry (K := K) (bdy v₀)) * lagV₀
        let rX : U' → Reg0 K := fun x => C0 (tourEntry (K := K) (bdy x.1)) * lagU' x * C0 (w0 x) ^ a.1
        refine ⟨r0 + ∑ x : U', rX x, ?_, ?_⟩
        · simp only [map_add, map_sum, r0, rX, map_mul, map_pow, eval0_eps0,
            zero_pow (by omega : ex0 ≠ 0), zero_mul, zero_add, eval0_C0, hlagU'_ev, if_pos h1]
        · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, mul_add, Finset.mul_sum]
          congr 1
          · rw [hlag_v₀, hw_v₀, inv_pow, ← pow_mul]
            simp only [r0, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
            have hpow : (t ^ 4)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * a.1))⁻¹ = t ^ ex0 := by
              have hinv : (t ^ 4)⁻¹ * (t ^ (4 * a.1))⁻¹ = (t ^ (4 + 4 * a.1))⁻¹ := by rw [← mul_inv, ← pow_add]
              calc
                (t ^ 4)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * a.1))⁻¹ = t ^ (4 * (d + 3)) * ((t ^ 4)⁻¹ * (t ^ (4 * a.1))⁻¹) := by ring
                _ = t ^ (4 * (d + 3)) * (t ^ (4 + 4 * a.1))⁻¹ := by rw [hinv]
                _ = t ^ (4 * (d + 3) - (4 + 4 * a.1)) := ratFuncX_pow_mul_inv (by omega)
                _ = t ^ ex0 := by congr 1; omega
            calc
              t ^ ex0 * tourEntry (K := RatFunc K) (bdy v₀) * (lagV₀ : RatFunc K)
                = ((t ^ 4)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * a.1))⁻¹) * (tourEntry (K := RatFunc K) (bdy v₀) * lagV₀) := by
                  rw [hpow]; ring
              _ = _ := by ring
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [hlag_U' x, hw_U' x]; simp only [rX, Subring.coe_mul, SubmonoidClass.coe_pow, hteC]
            calc
              _ = ((t ^ 4)⁻¹ * t ^ 4) * (tourEntry (K := RatFunc K) (bdy x.1) * (lagU' x : RatFunc K) * (C0 (w0 x)) ^ a.1) := by
                rw [inv_mul_cancel₀ (pow_ne_zero 4 ht_ne), one_mul]
              _ = _ := by ring
      · by_cases h2 : a.1 = d ∧ b.1 < d
        · have hbne : b.1 ≠ d := by omega
          have he4 : e = 4 := by simp [e, ea, eb, h2.1, h2.2]
          rw [if_neg hbne, if_pos h2.1, zero_add, he4, sum_split_a v₀]
          let ex0 := 4 * (d + 3) - 4 * b.1 - 4
          have hex0 : 1 ≤ ex0 := by omega
          let r0 : Reg0 K := eps0 ^ ex0 * C0 (tourEntry (K := K) (bdy v₀)) * lagV₀
          let rY : U' → Reg0 K := fun y => C0 (tourEntry (K := K) (bdy y.1)) * lagU' y * C0 (w0 y) ^ b.1
          refine ⟨r0 + ∑ y : U', rY y, ?_, ?_⟩
          · simp only [map_add, map_sum, r0, rY, map_mul, map_pow, eval0_eps0,
              zero_pow (by omega : ex0 ≠ 0), zero_mul, zero_add, eval0_C0, hlagU'_ev, if_neg h1, if_pos h2]
          · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, mul_add, Finset.mul_sum]
            congr 1
            · rw [hlag_v₀, hw_v₀, inv_pow, ← pow_mul]
              simp only [r0, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
              have hpow : (t ^ 4)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * b.1))⁻¹ = t ^ ex0 := by
                have hinv : (t ^ 4)⁻¹ * (t ^ (4 * b.1))⁻¹ = (t ^ (4 + 4 * b.1))⁻¹ := by rw [← mul_inv, ← pow_add]
                calc
                  (t ^ 4)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * b.1))⁻¹ = t ^ (4 * (d + 3)) * ((t ^ 4)⁻¹ * (t ^ (4 * b.1))⁻¹) := by ring
                  _ = t ^ (4 * (d + 3)) * (t ^ (4 + 4 * b.1))⁻¹ := by rw [hinv]
                  _ = t ^ (4 * (d + 3) - (4 + 4 * b.1)) := ratFuncX_pow_mul_inv (by omega)
                  _ = t ^ ex0 := by congr 1; omega
              calc
                t ^ ex0 * tourEntry (K := RatFunc K) (bdy v₀) * (lagV₀ : RatFunc K)
                  = ((t ^ 4)⁻¹ * t ^ (4 * (d + 3)) * (t ^ (4 * b.1))⁻¹) * (tourEntry (K := RatFunc K) (bdy v₀) * lagV₀) := by
                    rw [hpow]; ring
                _ = _ := by ring
            · refine Finset.sum_congr rfl fun y _ => ?_
              rw [hlag_U' y, hw_U' y]; simp only [rY, Subring.coe_mul, SubmonoidClass.coe_pow, hteC]
              calc
                _ = ((t ^ 4)⁻¹ * t ^ 4) * (tourEntry (K := RatFunc K) (bdy y.1) * (lagU' y : RatFunc K) * (C0 (w0 y)) ^ b.1) := by
                  rw [inv_mul_cancel₀ (pow_ne_zero 4 ht_ne), one_mul]
                _ = _ := by ring
        · -- Either `a < d ∧ b < d` (both 0) OR `a = d ∧ b = d` (identical sums cancel in char 2)!
          refine ⟨0, by simp [h1, h2], ?_⟩
          have ha_le : a.1 ≤ d := by have := a.2; omega
          have hb_le : b.1 ≤ d := by have := b.2; omega
          by_cases ha : a.1 = d
          · have hb : b.1 = d := by omega
            simp only [ha, hb, ↓reduceIte, char2_add_self, mul_zero, ZeroMemClass.coe_zero]
          · have hb : b.1 ≠ d := by omega
            simp only [if_neg ha, if_neg hb, add_zero, mul_zero, ZeroMemClass.coe_zero]
    rcases hbdy_reg with ⟨rB, hrB_ev, hrB_val⟩
    refine ⟨(∑ x : U', ∑ y : U', regUU x y) + (∑ x : U', regXv x) + (∑ y : U', regVy y) + rB, ?_, ?_⟩
    · have hev_UU : eval0 (∑ x : U', ∑ y : U', regUU x y) = 0 := by
        simp only [map_sum, regUU, map_mul, map_pow, eval0_eps0, zero_pow (by omega : 8 - e ≠ 0),
          zero_mul, Finset.sum_const_zero]
      have hev_Xv : eval0 (∑ x : U', regXv x) =
          if a.1 < d ∧ b.1 = d then ∑ x : U', tourEntry (K := K) (L.adj x.1 v₀) * lagWt w0 x * w0 x ^ a.1 else 0 := by
        by_cases h1 : a.1 < d ∧ b.1 = d
        · have hex0 : exXv = 0 := by simp [exXv, e, ea, eb, h1.1, h1.2]
          simp only [map_sum, regXv, hex0, pow_zero, one_mul, map_mul, map_pow, eval0_C0,
            hlagU'_ev, hlagV₀_ev, hf_ev, one_pow, mul_one, if_pos h1]
        · have hex_pos : exXv ≠ 0 := by have := a.2; have := b.2; simp only [exXv, e, ea, eb]; split_ifs <;> omega
          simp only [map_sum, regXv, map_mul, map_pow, eval0_eps0, zero_pow hex_pos, zero_mul,
            Finset.sum_const_zero, if_neg h1]
      have hev_Vy : eval0 (∑ y : U', regVy y) =
          if a.1 = d ∧ b.1 < d then ∑ y : U', tourEntry (K := K) (L.adj y.1 v₀) * lagWt w0 y * w0 y ^ b.1 else 0 := by
        by_cases h2 : a.1 = d ∧ b.1 < d
        · have hex0 : exVy = 0 := by simp [exVy, e, ea, eb, h2.1, h2.2]
          simp only [map_sum, regVy, hex0, pow_zero, one_mul, map_mul, map_pow, eval0_C0,
            hlagU'_ev, hlagV₀_ev, hf_ev, one_pow, mul_one, if_pos h2]
          exact sum_tour_flip_eq L v₀ hw0 (by rw [hcardU']; omega)
        · have hex_pos : exVy ≠ 0 := by have := a.2; have := b.2; simp only [exVy, e, ea, eb]; split_ifs <;> omega
          simp only [map_sum, regVy, map_mul, map_pow, eval0_eps0, zero_pow hex_pos, zero_mul,
            Finset.sum_const_zero, if_neg h2]
      simp only [map_add, hev_UU, hev_Xv, hev_Vy, hrB_ev, zero_add, L_lim, Matrix.of_apply]
      by_cases h1 : a.1 < d ∧ b.1 = d
      · have h2 : ¬ (a.1 = d ∧ b.1 < d) := by omega
        simp only [if_pos h1, if_neg h2, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by rw [tourEntry_add]; ring
      · by_cases h2 : a.1 = d ∧ b.1 < d
        · simp only [if_neg h1, if_pos h2, zero_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by rw [tourEntry_add]; ring
        · simp [h1, h2]
    · simp only [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, hregUU, hregXv, hregVy, hrB_val]
      have hrhs : (t ^ e)⁻¹ * ((∑ x : U, ∑ y : U, T x y) +
            (if b.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ a.1 else 0) +
            (if a.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ b.1 else 0)) =
          (t ^ e)⁻¹ * (∑ x : U', ∑ y : U', T x.1 y.1) + (t ^ e)⁻¹ * (∑ x : U', T x.1 v₀) +
          (t ^ e)⁻¹ * (∑ y : U', T v₀ y.1) +
          (t ^ e)⁻¹ * ((if b.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ a.1 else 0) +
            (if a.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ b.1 else 0)) := by
        rw [hsum_T]; ring
      change _ = (t ^ e)⁻¹ * ((∑ x : U, ∑ y : U, T x y) + _ + _)
      rw [hrhs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1; congr 1; congr 1
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  -- Assemble `A : Matrix _ _ (Reg0 K)` with `S * Q * S = A.map (Reg0 K).subtype`:
  let A : Matrix (Fin (d + 1) ⊕ Fin (d - 1)) (Fin (d + 1) ⊕ Fin (d - 1)) (Reg0 K) :=
    Matrix.of fun i j =>
      match i, j with
      | Sum.inl a, Sum.inl b => (hbox_reg a b).choose
      | Sum.inl r, Sum.inr c => (hbdr_reg r c).choose
      | Sum.inr c, Sum.inl r => (hbdr_reg r c).choose
      | Sum.inr _, Sum.inr _ => 0
  have hscaled : S * Q * S = A.map (Reg0 K).subtype := by
    ext i j
    rw [hSQS]
    cases i with
    | inl a =>
      cases j with
      | inl b => exact (hbox_reg a b).choose_spec.2.symm
      | inr c => exact (hbdr_reg a c).choose_spec.2.symm
    | inr c =>
      cases j with
      | inl r =>
        have hsym : sc (Sum.inr c) * sc (Sum.inl r) * Q (Sum.inr c) (Sum.inl r) =
            sc (Sum.inl r) * sc (Sum.inr c) * genBorderColMat w d (d - 1) E_col sh_col r c := by
          simp only [Q, codimBdyMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]; ring
        rw [hsym]; exact (hbdr_reg r c).choose_spec.2.symm
      | inr c' => simp [Q, codimBdyMat, A]
  refine det_ne_zero_of_scaled_reg0 Q S S A hscaled ?_
  have hevA : A.map eval0 = L_lim := by
    ext i j
    cases i with
    | inl a =>
      cases j with
      | inl b => exact (hbox_reg a b).choose_spec.1
      | inr c => exact (hbdr_reg a c).choose_spec.1
    | inr c =>
      cases j with
      | inl r => exact (hbdr_reg r c).choose_spec.1
      | inr c' => simp [A, L_lim]
  rw [hevA]
  -- Reindex `L_lim` to `(Fin d ⊕ Fin d)` so it equals `fromBlocks 0 H_d H_dᵀ 0`!
  let eIdx : (Fin d ⊕ Fin d) ≃ (Fin (d + 1) ⊕ Fin (d - 1)) :=
    { toFun := fun
        | Sum.inl r => Sum.inl r.castSucc
        | Sum.inr k =>
            match eHd.symm k with
            | Sum.inl c => Sum.inr c
            | Sum.inr () => Sum.inl (Fin.last d)
      invFun := fun
        | Sum.inl a => Fin.lastCases (Sum.inr (eHd (Sum.inr ()))) (fun r => Sum.inl r) a
        | Sum.inr c => Sum.inr (eHd (Sum.inl c))
      left_inv := fun
        | Sum.inl r => by simp
        | Sum.inr k => by
            dsimp only
            cases h : eHd.symm k with
            | inl c => dsimp only; rw [← h, Equiv.apply_symm_apply]
            | inr u => cases u; dsimp only; simp only [Fin.lastCases_last]; rw [← h, Equiv.apply_symm_apply]
      right_inv := fun
        | Sum.inl a => Fin.lastCases (by simp) (fun r => by simp) a
        | Sum.inr c => by simp }
  let H_d := (codim2LimitMat w0 d (fun c x => E_col c x.1) sh_col
    (fun x => L.adj x.1 v₀ + bdy x.1)).reindex (Equiv.refl _) eHd
  have hreidx : L_lim.reindex eIdx.symm eIdx.symm = Matrix.fromBlocks 0 H_d H_dᵀ 0 := by
    ext x y
    rcases x with r | k <;> rcases y with r' | k'
    · -- `(I₁, I₁) = 0`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        L_lim, Matrix.of_apply, Fin.val_castSucc, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
      have h1 : r.1 ≠ d := Nat.ne_of_lt r.2
      have h2 : r'.1 ≠ d := Nat.ne_of_lt r'.2
      simp [h1, h2]
    · -- `(I₁, I₂) = H_d`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₁₂, H_d, Equiv.refl_symm, Equiv.refl_apply, codim2LimitMat, Matrix.of_apply]
      cases hk : eHd.symm k' with
      | inl c =>
        simp only [L_lim, Matrix.of_apply, Fin.val_castSucc, r.2, ↓reduceIte]; rfl
      | inr u =>
        cases u
        simp only [L_lim, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, r.2, and_self, ↓reduceIte]; rfl
    · -- `(I₂, I₁) = H_dᵀ`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, H_d, Equiv.refl_symm, Equiv.refl_apply,
        codim2LimitMat, Matrix.of_apply]
      cases hk : eHd.symm k with
      | inl c =>
        simp only [L_lim, Matrix.of_apply, Fin.val_castSucc, r'.2, ↓reduceIte]; rfl
      | inr u =>
        cases u
        have h1 : ¬ (d < d ∧ r'.1 = d) := by omega
        simp only [L_lim, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, h1, ↓reduceIte, r'.2, and_self]; rfl
    · -- `(I₂, I₂) = 0`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      cases eHd.symm k with
      | inl c =>
        cases eHd.symm k' with
        | inl c' => simp [L_lim]
        | inr u => cases u; simp [L_lim]
      | inr u =>
        cases u
        cases eHd.symm k' with
        | inl c' => simp [L_lim]
        | inr u' => cases u'; simp [L_lim]
  rw [← Matrix.det_reindex_self eIdx.symm, hreidx, det_fromBlocks_offdiag_char2]
  exact mul_ne_zero hHd hHd

set_option maxHeartbeats 600000 in
/-- **Shared Block-Triangular `t → ∞` Reduction (`block_tri_t_infty_reduction`):**
Covers BOTH Theorem 1.22 Step 4 (`n₀ = s + 1, n₁ = s, |A| = s + 2, |B| = s + 2`) AND
Theorem 1.23 Step 5 (`n₀ = s + 1, n₁ = s - 1, |A| = s + 2, |B| = s + 1`)!
On `U` partitioned into `A = {x // P x}` (`|A| = n₀ + 1`) and `B = {x // ¬ P x}` (`|B| = b_sz ≥ n₁ + 1`),
specializing `w x = C0 (wA x)` (`x ∈ A`) and `w y = C0 (wB y) * t⁻¹` (`y ∈ B`, with `wB y ≠ 0`),
if `(hankelBorderMat wA n₀ (C₀|_A)).det ≠ 0` AND `(hankelBorderMat wB n₁ (C₁|_B)).det ≠ 0`,
then `(splitHankelMat w n₀ n₁ C₀ C₁).det ≠ 0`! -/
theorem block_tri_t_infty_reduction {U K : Type} [Fintype U] [DecidableEq U] [Field K] [CharP K 2]
    (P : U → Prop) [DecidablePred P] {n₀ n₁ b_sz : ℕ}
    (hA : Fintype.card {x : U // P x} = n₀ + 1)
    (hB : Fintype.card {x : U // ¬ P x} = b_sz)
    (hn₁ : n₁ + 1 ≤ b_sz)
    (C₀ : Fin n₀ → U → ZMod 2) (C₁ : Fin n₁ → U → ZMod 2)
    (wA : {x : U // P x} → K) (hwA : Function.Injective wA)
    (wB : {x : U // ¬ P x} → K) (hwB : Function.Injective wB) (hwB_ne : ∀ y, wB y ≠ 0)
    (hTL : (hankelBorderMat wA n₀ (fun c x => C₀ c x.1)).det ≠ 0)
    (hBR : (hankelBorderMat wB n₁ (fun c y => C₁ c y.1)).det ≠ 0) :
    ∃ w : U → RatFunc K, Function.Injective w ∧
      ((splitHankelMat w n₀ n₁ C₀ C₁).reindex (Equiv.refl _) finSumFinEquiv).det ≠ 0 := by
  let A := {x : U // P x}
  let B := {x : U // ¬ P x}
  let t : RatFunc K := RatFunc.X
  have ht_ne : t ≠ 0 := RatFunc.X_ne_zero
  have hteC : ∀ b : ZMod 2, (C0 (tourEntry (K := K) b) : RatFunc K) = tourEntry (K := RatFunc K) b :=
    fun b => by rw [C0_val, tourEntry_map]
  -- Specialize `w x = C0 (wA x)` (`x ∈ A`), `w y = C0 (wB y) * t⁻¹` (`y ∈ B`):
  let w : U → RatFunc K := fun u => if hu : P u then C0 (wA ⟨u, hu⟩) else (C0 (wB ⟨u, hu⟩) : RatFunc K) * t⁻¹
  have hw_A : ∀ x : A, w x.1 = (C0 (wA x) : RatFunc K) := fun x => by simp [w, x.2]
  have hw_B : ∀ y : B, w y.1 = (C0 (wB y) : RatFunc K) * t⁻¹ := fun y => by simp [w, y.2]
  have hw_inj : Function.Injective w := by
    intro u v huv
    have hnot : ∀ (a b : K), b ≠ 0 → (C0 a : RatFunc K) ≠ (C0 b : RatFunc K) * t⁻¹ := fun a b hb h => by
      have h1 : (C0 a * eps0 : Reg0 K) = C0 b := by
        apply Subtype.ext; change (C0 a : RatFunc K) * t = C0 b
        rw [h, mul_assoc, inv_mul_cancel₀ ht_ne, mul_one]
      have hev := congrArg eval0 h1
      simp only [map_mul, eval0_C0, eval0_eps0, mul_zero] at hev
      exact hb hev.symm
    by_cases hu : P u <;> by_cases hv : P v
    · rw [hw_A ⟨u, hu⟩, hw_A ⟨v, hv⟩] at huv
      have hev := congrArg eval0 (Subtype.ext huv : (C0 (wA ⟨u, hu⟩) : Reg0 K) = C0 (wA ⟨v, hv⟩))
      simp only [eval0_C0] at hev; exact congrArg Subtype.val (hwA hev)
    · rw [hw_A ⟨u, hu⟩, hw_B ⟨v, hv⟩] at huv; exact absurd huv (hnot _ _ (hwB_ne _))
    · rw [hw_B ⟨u, hu⟩, hw_A ⟨v, hv⟩] at huv; exact absurd huv.symm (hnot _ _ (hwB_ne _))
    · rw [hw_B ⟨u, hu⟩, hw_B ⟨v, hv⟩] at huv
      have hC : (C0 (wB ⟨u, hu⟩) : RatFunc K) = C0 (wB ⟨v, hv⟩) := mul_right_cancel₀ (inv_ne_zero ht_ne) huv
      have hev := congrArg eval0 (Subtype.ext hC : (C0 (wB ⟨u, hu⟩) : Reg0 K) = C0 (wB ⟨v, hv⟩))
      simp only [eval0_C0] at hev; exact congrArg Subtype.val (hwB hev)
  refine ⟨w, hw_inj, ?_⟩
  -- Splitting `∑ u : U` into `∑ x : A` and `∑ y : B`:
  have hsum_AB : ∀ (F : U → RatFunc K), (∑ u : U, F u) = (∑ x : A, F x.1) + ∑ y : B, F y.1 := fun F => by
    let eAB : (A ⊕ B) ≃ U :=
      { toFun := fun | Sum.inl x => x.1 | Sum.inr y => y.1
        invFun := fun u => if hu : P u then Sum.inl ⟨u, hu⟩ else Sum.inr ⟨u, hu⟩
        left_inv := fun | Sum.inl x => by simp [x.2] | Sum.inr y => by simp [y.2]
        right_inv := fun u => by by_cases hu : P u <;> simp [hu] }
    rw [← Equiv.sum_comp eAB, Fintype.sum_sum_type]; rfl
  -- Key `Reg0 K` factorizations for `w x + w y`, `lagWt w x`, `lagWt w y`:
  let g : A → B → Reg0 K := fun x y => C0 (wB y) + eps0 * C0 (wA x)
  have hg_ev : ∀ x y, eval0 (g x y) = wB y := fun x y => by simp [g]
  have hg_ne : ∀ x y, eval0 (g x y) ≠ 0 := fun x y => by rw [hg_ev]; exact hwB_ne y
  have hxy : ∀ (x : A) (y : B), w x.1 + w y.1 = (g x y : RatFunc K) * t⁻¹ := fun x y => by
    rw [hw_A x, hw_B y]
    simp only [g, Subring.coe_add, Subring.coe_mul, eps0_val]
    have hm : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_ne
    calc
      (C0 (wA x) : RatFunc K) + C0 (wB y) * t⁻¹ = C0 (wB y) * t⁻¹ + (t * t⁻¹) * C0 (wA x) := by rw [hm]; ring
      _ = _ := by ring
  let prodB : K := ∏ y : B, wB y
  have hprodB_ne : prodB ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => hwB_ne y
  let lagRegA : A → Reg0 K := fun x => C0 (lagWt wA x) * ∏ y : B, invReg0 (g x y) (hg_ne x y)
  let lagRegB : B → Reg0 K := fun y => C0 (lagWt wB y) * ∏ x : A, invReg0 (g x y) (hg_ne x y)
  have hlagRegA_ev : ∀ x : A, eval0 (lagRegA x) = prodB⁻¹ * lagWt wA x := fun x => by
    simp only [lagRegA, map_mul, map_prod, eval0_C0, eval0_invReg0, hg_ev, prodB, Finset.prod_inv_distrib, mul_comm]
  have hlagRegB_ev : ∀ y : B, eval0 (lagRegB y) = lagWt wB y * (wB y ^ (n₀ + 1))⁻¹ := fun y => by
    simp only [lagRegB, map_mul, map_prod, eval0_C0, eval0_invReg0, hg_ev, Finset.prod_const,
      Finset.card_univ, ← inv_pow]
    rw [show Fintype.card A = n₀ + 1 from hA]
  have hlag_A : ∀ x : A, lagWt w x.1 = t ^ b_sz * (lagRegA x : RatFunc K) := fun x => by
    unfold lagWt
    have hsplit : (∏ v ∈ (Finset.univ : Finset U).erase x.1, (w x.1 - w v)) =
        (∏ z ∈ (Finset.univ : Finset A).erase x, (C0 (wA x - wA z) : RatFunc K)) *
        (∏ y : B, ((g x y : RatFunc K) * t⁻¹)) := by
      let eP : ({z : A // z ≠ x} ⊕ B) ≃ {v : U // v ≠ x.1} :=
        { toFun := fun | Sum.inl z => ⟨z.1.1, fun h => z.2 (Subtype.ext h)⟩ | Sum.inr y => ⟨y.1, fun h => y.2 (h ▸ x.2)⟩
          invFun := fun v => if hv : P v.1 then Sum.inl ⟨⟨v.1, hv⟩, fun h => v.2 (congrArg Subtype.val h)⟩
            else Sum.inr ⟨v.1, hv⟩
          left_inv := fun
            | Sum.inl z => by simp [z.1.2]
            | Sum.inr y => by simp [y.2]
          right_inv := fun v => by by_cases hv : P v.1 <;> simp [hv] }
      have h1 : (∏ v ∈ (Finset.univ : Finset U).erase x.1, (w x.1 - w v)) =
          ∏ v : {v : U // v ≠ x.1}, (w x.1 - w v.1) := by
        symm; refine Finset.prod_bij (fun v _ => v.1) (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have h2 : (∏ z ∈ (Finset.univ : Finset A).erase x, (C0 (wA x - wA z) : RatFunc K)) =
          ∏ z : {z : A // z ≠ x}, (C0 (wA x - wA z.1) : RatFunc K) := by
        symm; refine Finset.prod_bij (fun z _ => z.1) (fun z _ => Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [h1, h2, ← Equiv.prod_comp eP, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun z _ => by simp only [eP, Equiv.coe_fn_mk, hw_A, C0_val, map_sub]
      · refine Finset.prod_congr rfl fun y _ => by simp only [eP, Equiv.coe_fn_mk, char2_sub_eq_add, hxy x y]
    rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hB, inv_pow]
    have hAprod : (∏ z ∈ (Finset.univ : Finset A).erase x, (C0 (wA x - wA z) : RatFunc K)) =
        (C0 (∏ z ∈ (Finset.univ : Finset A).erase x, (wA x - wA z)) : RatFunc K) := by
      simp only [C0_val, map_prod]
    rw [hAprod]
    simp only [lagRegA, lagWt, Subring.coe_mul, SubmonoidClass.coe_finsetProd, invReg0_val, C0_val, map_inv₀]
    rw [mul_inv, mul_inv, inv_inv, Finset.prod_inv_distrib]; ring
  have hlag_B : ∀ y : B, lagWt w y.1 = t ^ (n₀ + b_sz) * (lagRegB y : RatFunc K) := fun y => by
    unfold lagWt
    have hsplit : (∏ v ∈ (Finset.univ : Finset U).erase y.1, (w y.1 - w v)) =
        (∏ z ∈ (Finset.univ : Finset B).erase y, ((C0 (wB y - wB z) : RatFunc K) * t⁻¹)) *
        (∏ x : A, ((g x y : RatFunc K) * t⁻¹)) := by
      let eP : ({z : B // z ≠ y} ⊕ A) ≃ {v : U // v ≠ y.1} :=
        { toFun := fun | Sum.inl z => ⟨z.1.1, fun h => z.2 (Subtype.ext h)⟩ | Sum.inr x => ⟨x.1, fun h => y.2 (h ▸ x.2)⟩
          invFun := fun v => if hv : P v.1 then Sum.inr ⟨v.1, hv⟩
            else Sum.inl ⟨⟨v.1, hv⟩, fun h => v.2 (congrArg Subtype.val h)⟩
          left_inv := fun
            | Sum.inl z => by simp [z.1.2]
            | Sum.inr x => by simp [x.2]
          right_inv := fun v => by by_cases hv : P v.1 <;> simp [hv] }
      have h1 : (∏ v ∈ (Finset.univ : Finset U).erase y.1, (w y.1 - w v)) =
          ∏ v : {v : U // v ≠ y.1}, (w y.1 - w v.1) := by
        symm; refine Finset.prod_bij (fun v _ => v.1) (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have h2 : (∏ z ∈ (Finset.univ : Finset B).erase y, ((C0 (wB y - wB z) : RatFunc K) * t⁻¹)) =
          ∏ z : {z : B // z ≠ y}, ((C0 (wB y - wB z.1) : RatFunc K) * t⁻¹) := by
        symm; refine Finset.prod_bij (fun z _ => z.1) (fun z _ => Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [h1, h2, ← Equiv.prod_comp eP, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun z _ => by
          simp only [eP, Equiv.coe_fn_mk, hw_B, C0_val, map_sub]; ring
      · refine Finset.prod_congr rfl fun x _ => by
          simp only [eP, Equiv.coe_fn_mk, char2_sub_eq_add, add_comm (w y.1) (w x.1), hxy x y]
    have hcard_erase : ((Finset.univ : Finset B).erase y).card = b_sz - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hB]
    rw [hsplit, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      hcard_erase, Finset.card_univ, hA, inv_pow, inv_pow]
    have hBprod : (∏ z ∈ (Finset.univ : Finset B).erase y, (C0 (wB y - wB z) : RatFunc K)) =
        (C0 (∏ z ∈ (Finset.univ : Finset B).erase y, (wB y - wB z)) : RatFunc K) := by
      simp only [C0_val, map_prod]
    rw [hBprod]
    simp only [lagRegB, lagWt, Subring.coe_mul, SubmonoidClass.coe_finsetProd, invReg0_val, C0_val, map_inv₀]
    rw [mul_inv, mul_inv, mul_inv, inv_inv, inv_inv, Finset.prod_inv_distrib]
    have hexp : t ^ (b_sz - 1) * t ^ (n₀ + 1) = t ^ (n₀ + b_sz) := by
      rw [← pow_add]; congr 1; omega
    calc
      ((algebraMap K (RatFunc K) (∏ r ∈ Finset.univ.erase y, (wB y - wB r)))⁻¹ * t ^ (b_sz - 1)) *
          ((∏ x : A, (g x y : RatFunc K))⁻¹ * t ^ (n₀ + 1))
        = (t ^ (b_sz - 1) * t ^ (n₀ + 1)) *
            ((algebraMap K (RatFunc K) (∏ r ∈ Finset.univ.erase y, (wB y - wB r)))⁻¹ * (∏ x : A, (g x y : RatFunc K))⁻¹) := by ring
      _ = _ := by rw [hexp]
  -- Left row-scaling diagonal matrix `S` on `Fin (n₀ + n₁)`:
  -- row `r < n₀` ↦ `(t^b_sz)⁻¹`, row `r = n₀ + r'` ↦ `(t^(b_sz - 1 - r'))⁻¹`!
  let M := (splitHankelMat w n₀ n₁ C₀ C₁).reindex (Equiv.refl _) finSumFinEquiv
  let rowExp : Fin (n₀ + n₁) → ℕ := fun r => if r.1 < n₀ then b_sz else b_sz - 1 - (r.1 - n₀)
  let S : Matrix (Fin (n₀ + n₁)) (Fin (n₀ + n₁)) (RatFunc K) := Matrix.diagonal fun r => (t ^ rowExp r)⁻¹
  -- Target block upper-triangular limit matrix at `t = 0`:
  let A_reg : Matrix (Fin (n₀ + n₁)) (Fin (n₀ + n₁)) (Reg0 K) :=
    Matrix.of fun r j =>
      let e := rowExp r
      match finSumFinEquiv.symm j with
      | Sum.inl c =>
          (∑ x : A, eps0 ^ (b_sz - e) * C0 (tourEntry (K := K) (C₀ c x.1)) * lagRegA x * C0 (wA x) ^ r.1) +
          (∑ y : B, eps0 ^ (n₀ + b_sz - r.1 - e) * C0 (tourEntry (K := K) (C₀ c y.1)) * lagRegB y * C0 (wB y) ^ r.1)
      | Sum.inr c =>
          (∑ x : A, eps0 ^ (b_sz - e) * C0 (tourEntry (K := K) (C₁ c x.1)) * lagRegA x * C0 (wA x) ^ (r.1 + 1)) +
          (∑ y : B, eps0 ^ (n₀ + b_sz - (r.1 + 1) - e) * C0 (tourEntry (K := K) (C₁ c y.1)) * lagRegB y * C0 (wB y) ^ (r.1 + 1))
  have hscaled : S * M * 1 = A_reg.map (Reg0 K).subtype := by
    rw [Matrix.mul_one]
    ext r j
    simp only [S, M, Matrix.diagonal_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.map_apply, A_reg, Matrix.of_apply, splitHankelMat]
    have he_le : rowExp r ≤ b_sz := by simp only [rowExp]; split_ifs <;> omega
    cases hj : finSumFinEquiv.symm j with
    | inl c =>
      dsimp only
      have hre : rowExp r + r.1 ≤ n₀ + b_sz := by have := r.2; simp only [rowExp]; split_ifs <;> omega
      rw [hsum_AB, mul_add, map_add, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [hlag_A x, hw_A x]
        simp only [map_mul, map_pow, Subring.coe_subtype, eps0_val, hteC]
        have hpow : (t ^ rowExp r)⁻¹ * t ^ b_sz = t ^ (b_sz - rowExp r) := by
          rw [mul_comm]; exact ratFuncX_pow_mul_inv he_le
        calc
          (t ^ rowExp r)⁻¹ * (tourEntry (K := RatFunc K) (C₀ c x.1) * (t ^ b_sz * lagRegA x) * (C0 (wA x)) ^ r.1)
            = ((t ^ rowExp r)⁻¹ * t ^ b_sz) * (tourEntry (K := RatFunc K) (C₀ c x.1) * lagRegA x * (C0 (wA x)) ^ r.1) := by ring
          _ = _ := by rw [hpow]; ring
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [hlag_B y, hw_B y, mul_pow, inv_pow]
        simp only [map_mul, map_pow, Subring.coe_subtype, eps0_val, hteC]
        have hpow : (t ^ rowExp r)⁻¹ * t ^ (n₀ + b_sz) * (t ^ r.1)⁻¹ = t ^ (n₀ + b_sz - r.1 - rowExp r) := by
          have hinv : (t ^ rowExp r)⁻¹ * (t ^ r.1)⁻¹ = (t ^ (rowExp r + r.1))⁻¹ := by rw [← mul_inv, ← pow_add]
          calc
            (t ^ rowExp r)⁻¹ * t ^ (n₀ + b_sz) * (t ^ r.1)⁻¹ = t ^ (n₀ + b_sz) * ((t ^ rowExp r)⁻¹ * (t ^ r.1)⁻¹) := by ring
            _ = t ^ (n₀ + b_sz) * (t ^ (rowExp r + r.1))⁻¹ := by rw [hinv]
            _ = t ^ (n₀ + b_sz - (rowExp r + r.1)) := ratFuncX_pow_mul_inv hre
            _ = t ^ (n₀ + b_sz - r.1 - rowExp r) := by congr 1; omega
        calc
          (t ^ rowExp r)⁻¹ * (tourEntry (K := RatFunc K) (C₀ c y.1) * (t ^ (n₀ + b_sz) * lagRegB y) *
              ((C0 (wB y) : RatFunc K) ^ r.1 * (t ^ r.1)⁻¹))
            = ((t ^ rowExp r)⁻¹ * t ^ (n₀ + b_sz) * (t ^ r.1)⁻¹) *
                (tourEntry (K := RatFunc K) (C₀ c y.1) * lagRegB y * (C0 (wB y)) ^ r.1) := by ring
          _ = _ := by rw [hpow]; ring
    | inr c =>
      dsimp only
      have hre : rowExp r + (r.1 + 1) ≤ n₀ + b_sz := by have := r.2; simp only [rowExp]; split_ifs <;> omega
      rw [hsum_AB, mul_add, map_add, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [hlag_A x, hw_A x]
        simp only [map_mul, map_pow, Subring.coe_subtype, eps0_val, hteC]
        have hpow : (t ^ rowExp r)⁻¹ * t ^ b_sz = t ^ (b_sz - rowExp r) := by
          rw [mul_comm]; exact ratFuncX_pow_mul_inv he_le
        calc
          (t ^ rowExp r)⁻¹ * (tourEntry (K := RatFunc K) (C₁ c x.1) * (t ^ b_sz * lagRegA x) * (C0 (wA x)) ^ (r.1 + 1))
            = ((t ^ rowExp r)⁻¹ * t ^ b_sz) * (tourEntry (K := RatFunc K) (C₁ c x.1) * lagRegA x * (C0 (wA x)) ^ (r.1 + 1)) := by ring
          _ = _ := by rw [hpow]; ring
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [hlag_B y, hw_B y, mul_pow, inv_pow]
        simp only [map_mul, map_pow, Subring.coe_subtype, eps0_val, hteC]
        have hpow : (t ^ rowExp r)⁻¹ * t ^ (n₀ + b_sz) * (t ^ (r.1 + 1))⁻¹ = t ^ (n₀ + b_sz - (r.1 + 1) - rowExp r) := by
          have hinv : (t ^ rowExp r)⁻¹ * (t ^ (r.1 + 1))⁻¹ = (t ^ (rowExp r + (r.1 + 1)))⁻¹ := by rw [← mul_inv, ← pow_add]
          calc
            (t ^ rowExp r)⁻¹ * t ^ (n₀ + b_sz) * (t ^ (r.1 + 1))⁻¹ = t ^ (n₀ + b_sz) * ((t ^ rowExp r)⁻¹ * (t ^ (r.1 + 1))⁻¹) := by ring
            _ = t ^ (n₀ + b_sz) * (t ^ (rowExp r + (r.1 + 1)))⁻¹ := by rw [hinv]
            _ = t ^ (n₀ + b_sz - (rowExp r + (r.1 + 1))) := ratFuncX_pow_mul_inv hre
            _ = t ^ (n₀ + b_sz - (r.1 + 1) - rowExp r) := by congr 1; omega
        calc
          (t ^ rowExp r)⁻¹ * (tourEntry (K := RatFunc K) (C₁ c y.1) * (t ^ (n₀ + b_sz) * lagRegB y) *
              ((C0 (wB y) : RatFunc K) ^ (r.1 + 1) * (t ^ (r.1 + 1))⁻¹))
            = ((t ^ rowExp r)⁻¹ * t ^ (n₀ + b_sz) * (t ^ (r.1 + 1))⁻¹) *
                (tourEntry (K := RatFunc K) (C₁ c y.1) * lagRegB y * (C0 (wB y)) ^ (r.1 + 1)) := by ring
          _ = _ := by rw [hpow]; ring
  refine det_ne_zero_of_scaled_reg0 M S 1 A_reg hscaled ?_
  -- Reindex `A_reg.map eval0` by `finSumFinEquiv.symm` to expose block upper-triangular form!
  let M_blk := (A_reg.map eval0).reindex finSumFinEquiv.symm finSumFinEquiv.symm
  have hblk_eq : M_blk = Matrix.fromBlocks
      (prodB⁻¹ • hankelBorderMat wA n₀ (fun c x => C₀ c x.1))
      (Matrix.of fun r c => M_blk (Sum.inl r) (Sum.inr c))
      0
      (hankelBorderMat wB n₁ (fun c y => C₁ c y.1)) := by
    ext x y
    rcases x with r₀ | r₁ <;> rcases y with c₀ | c₁
    · -- Top-left: `ΠB⁻¹ • hankelBorderMat wA n₀ C₀`!
      simp only [M_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.map_apply, A_reg, Matrix.of_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul, hankelBorderMat]
      have hr : (finSumFinEquiv (Sum.inl r₀ : Fin n₀ ⊕ Fin n₁)).1 = r₀.1 := by simp [finSumFinEquiv]
      have hre : rowExp (finSumFinEquiv (Sum.inl r₀ : Fin n₀ ⊕ Fin n₁)) = b_sz := by
        simp [rowExp, r₀.2]
      have hBpos : n₀ + b_sz - r₀.1 - b_sz ≠ 0 := by omega
      simp only [hre, hr, Nat.sub_self, pow_zero, one_mul, map_add, map_sum, map_mul, map_pow,
        eval0_eps0, zero_pow hBpos, zero_mul, Finset.sum_const_zero, add_zero, eval0_C0,
        hlagRegA_ev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    · -- Top-right: untouched (`rfl`)
      rfl
    · -- Bottom-left: `0`!
      simp only [M_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.map_apply, A_reg, Matrix.of_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hr : (finSumFinEquiv (Sum.inr r₁ : Fin n₀ ⊕ Fin n₁)).1 = n₀ + r₁.1 := by simp [finSumFinEquiv]
      have hre : rowExp (finSumFinEquiv (Sum.inr r₁ : Fin n₀ ⊕ Fin n₁)) = b_sz - 1 - r₁.1 := by
        simp only [rowExp, hr, not_lt.mpr (Nat.le_add_right n₀ r₁.1), ↓reduceIte, Nat.add_sub_cancel_left]
      have hApos : b_sz - (b_sz - 1 - r₁.1) ≠ 0 := by have := r₁.2; omega
      have hBpos : n₀ + b_sz - (n₀ + r₁.1) - (b_sz - 1 - r₁.1) ≠ 0 := by have := r₁.2; omega
      simp only [hre, hr, map_add, map_sum, map_mul, map_pow, eval0_eps0,
        zero_pow hApos, zero_pow hBpos, zero_mul, Finset.sum_const_zero, add_zero]
    · -- Bottom-right: `hankelBorderMat wB n₁ C₁`!
      simp only [M_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.map_apply, A_reg, Matrix.of_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂, hankelBorderMat]
      have hr : (finSumFinEquiv (Sum.inr r₁ : Fin n₀ ⊕ Fin n₁)).1 = n₀ + r₁.1 := by simp [finSumFinEquiv]
      have hre : rowExp (finSumFinEquiv (Sum.inr r₁ : Fin n₀ ⊕ Fin n₁)) = b_sz - 1 - r₁.1 := by
        simp only [rowExp, hr, not_lt.mpr (Nat.le_add_right n₀ r₁.1), ↓reduceIte, Nat.add_sub_cancel_left]
      have hApos : b_sz - (b_sz - 1 - r₁.1) ≠ 0 := by have := r₁.2; omega
      have hBzero : n₀ + b_sz - (n₀ + r₁.1 + 1) - (b_sz - 1 - r₁.1) = 0 := by have := r₁.2; omega
      simp only [hre, hr, hBzero, pow_zero, one_mul, map_add, map_sum, map_mul, map_pow,
        eval0_eps0, zero_pow hApos, zero_mul, Finset.sum_const_zero, zero_add, eval0_C0, hlagRegB_ev]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpow : (wB y ^ (n₀ + 1))⁻¹ * wB y ^ (n₀ + r₁.1 + 1) = wB y ^ r₁.1 := by
        have h1 : wB y ^ (n₀ + r₁.1 + 1) = wB y ^ (n₀ + 1) * wB y ^ r₁.1 := by
          rw [← pow_add]; congr 1; omega
        rw [h1, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hwB_ne y)), one_mul]
      calc
        tourEntry (K := K) (C₁ c₁ y.1) * (lagWt wB y * (wB y ^ (n₀ + 1))⁻¹) * wB y ^ (n₀ + r₁.1 + 1)
          = tourEntry (K := K) (C₁ c₁ y.1) * lagWt wB y * ((wB y ^ (n₀ + 1))⁻¹ * wB y ^ (n₀ + r₁.1 + 1)) := by ring
        _ = _ := by rw [hpow]
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm]
  change M_blk.det ≠ 0
  rw [hblk_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hprodB_ne)) hTL) hBR

end SharedLimitLemmas

/-! ### Section 2: Theorem 1.22 — Conjecture D for ALL `N = 4s + 8, (4s + 3, 2)` (`s ≥ 0`) -/

section Theorem122

/-- Helper: `blockDet` symmetry in char 2 (`g(A, B) = g(B, A)`). -/
lemma g_symm_finset {V : Type} [Fintype V] [DecidableEq V] (L : Tournament V)
    (A B : Finset V) (hcard : A.card = B.card) :
    blockDet (Matrix.of L.adj) A B + blockDet (Matrix.of (fun u v => L.adj v u)) A B =
    blockDet (Matrix.of L.adj) B A + blockDet (Matrix.of (fun u v => L.adj v u)) B A := by
  let m := A.card
  let eA : Fin m ≃ A := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq (by simp [m, hcard])).symm
  rw [blockDet_eq_det _ A B eA eB, blockDet_eq_det _ A B eA eB,
    blockDet_eq_det _ B A eB eA, blockDet_eq_det _ B A eB eA]
  have h1 : (Matrix.of L.adj).submatrix (fun i => (eA i).1) (fun j => (eB j).1) =
      ((Matrix.of (fun u v => L.adj v u)).submatrix (fun i => (eB i).1) (fun j => (eA j).1))ᵀ := rfl
  have h2 : (Matrix.of (fun u v => L.adj v u)).submatrix (fun i => (eA i).1) (fun j => (eB j).1) =
      ((Matrix.of L.adj).submatrix (fun i => (eB i).1) (fun j => (eA j).1))ᵀ := rfl
  rw [h1, h2, Matrix.det_transpose, Matrix.det_transpose, add_comm]

/-- Helper: restricting `AffColIndep` to a subset of columns preserves `AffColIndep`. -/
lemma affColIndep_comp_inj {R : Type*} {s₁ s₂ : ℕ} (E : Fin s₂ → R → ZMod 2)
    (hInd : AffColIndep E) (f : Fin s₁ ↪ Fin s₂) :
    AffColIndep (fun i => E (f i)) := by
  intro c α hrel
  let c' : Fin s₂ → ZMod 2 := fun j => if h : ∃ i, f i = j then c h.choose else 0
  have hrel' : ∀ q : R, (∑ j : Fin s₂, c' j * E j q) + α = 0 := fun q => by
    have hsum : (∑ j : Fin s₂, c' j * E j q) = ∑ i : Fin s₁, c i * E (f i) q := by
      rw [← Finset.sum_filter_of_ne (p := fun j => ∃ i, f i = j)
        (fun j _ hne => by by_contra h; exact hne (by simp [c', h]))]
      symm
      refine Finset.sum_bij (fun i _ => f i)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩)
        (fun _ _ _ _ h => f.injective h)
        (fun j hj => let h := (Finset.mem_filter.mp hj).2; ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩)
        (fun i _ => by
          simp [c'])
    rw [hsum]; exact hrel q
  rcases hInd c' α hrel' with ⟨hc'0, hα0⟩
  refine ⟨fun i => ?_, hα0⟩
  have h1 := hc'0 (f i)
  have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
  have hc : hex.choose = i := f.injective hex.choose_spec
  simpa [c', hex, hc] using h1

set_option maxHeartbeats 2000000 in
/-- **Theorem 1.22 (`conjd_4s_plus_8`, ALL `s ≥ 0`, i.e., `N = 8, 12, 16, 20, ...`, 100% Pure Math):**
For EVERY integer `s ≥ 0` and EVERY tournament `L` on `N = 4s + 8` vertices, the bilinear form
`B_{4s + 8, L}` on `P_{4s + 3, 2}` is non-degenerate over BOTH `𝔽₂(w₁, ..., w_N)` AND `ℚ(w₁, ..., w_N)`! -/
theorem conjd_4s_plus_8 (s : ℕ) (L : Tournament (Fin (4 * s + 8))) :
    (biformMat L (genNodes (4 * s + 8) (ZMod 2)) (4 * s + 3) 2).det ≠ 0 ∧
    (biformMat L (genNodes (4 * s + 8) ℚ) (4 * s + 3) 2).det ≠ 0 := by
  -- Step 1: Apply Theorem 1.12 (`g4_cycle_parity_thm`) to `L` on `4 * (s + 2)` vertices!
  let k := s + 2
  have hk : 1 ≤ k := by omega
  have hN : 4 * s + 8 = 4 * k := by omega
  let eN : Fin (4 * k) ≃ Fin (4 * s + 8) := finCongr hN.symm
  let L_k : Tournament (Fin (4 * k)) :=
    ⟨fun u v => L.adj (eN u) (eN v), fun u => L.irrefl (eN u),
     fun u v h => L.complete (eN u) (eN v) (fun h' => h (eN.injective h'))⟩
  rcases (g4_cycle_parity_thm hk L_k).2 with ⟨col, hcol_mem⟩
  simp only [g4Cycles, Finset.mem_filter] at hcol_mem
  have hcol_ord : col ∈ ord4Part k := (Finset.mem_filter.mp hcol_mem.1).1
  have hcol_card : ∀ c : ZMod 4, (colorClass col c).card = k := mem_ord4Part.mp hcol_ord
  have hcol_g : ∀ c : ZMod 4,
      blockDet (Matrix.of L_k.adj) (colorClass col c) (colorClass col (c + 1)) +
      blockDet (Matrix.of (fun u v => L_k.adj v u)) (colorClass col c) (colorClass col (c + 1)) = 1 := by
    intro c
    have hprod := hcol_mem.2
    unfold g4Weight at hprod
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 (blockDet (Matrix.of L_k.adj) (colorClass col c) (colorClass col (c + 1)) +
      blockDet (Matrix.of (fun u v => L_k.adj v u)) (colorClass col c) (colorClass col (c + 1))) with h0 | h1
    · exfalso
      have hzero : (∏ c' : ZMod 4, (blockDet (Matrix.of L_k.adj) (colorClass col c') (colorClass col (c' + 1)) +
          blockDet (Matrix.of (fun u v => L_k.adj v u)) (colorClass col c') (colorClass col (c' + 1)))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c) h0
      rw [hzero] at hprod; exact zero_ne_one hprod
    · exact h1
  -- Transport `B c := (colorClass col c).image eN` to `Fin (4 * s + 8)`!
  let B : ZMod 4 → Finset (Fin (4 * s + 8)) := fun c => (colorClass col c).image eN
  have hB_card : ∀ c : ZMod 4, (B c).card = s + 2 := fun c => by
    rw [Finset.card_image_of_injective _ eN.injective, hcol_card c]
  have hB_disj : ∀ c₁ c₂ : ZMod 4, c₁ ≠ c₂ → Disjoint (B c₁) (B c₂) := fun c₁ c₂ hne => by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨u₂, hu₂, heq⟩
    have hu : u₁ = u₂ := eN.injective heq.symm
    subst hu
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hB_g : ∀ c : ZMod 4,
      blockDet (Matrix.of L.adj) (B c) (B (c + 1)) +
      blockDet (Matrix.of (fun u v => L.adj v u)) (B c) (B (c + 1)) = 1 := fun c => by
    let e1 : Fin k ≃ colorClass col c := (Fintype.equivFinOfCardEq (by simp [hcol_card c])).symm
    let e2 : Fin k ≃ colorClass col (c + 1) := (Fintype.equivFinOfCardEq (by simp [hcol_card (c + 1)])).symm
    let e1' : Fin k ≃ B c := e1.trans
      { toFun := fun u => ⟨eN u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩
        invFun := fun v => ⟨eN.symm v.1, by rcases Finset.mem_image.mp v.2 with ⟨u, hu, heq⟩; simpa [← heq] using hu⟩
        left_inv := fun _ => Subtype.ext (eN.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (eN.apply_symm_apply _) }
    let e2' : Fin k ≃ B (c + 1) := e2.trans
      { toFun := fun u => ⟨eN u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩
        invFun := fun v => ⟨eN.symm v.1, by rcases Finset.mem_image.mp v.2 with ⟨u, hu, heq⟩; simpa [← heq] using hu⟩
        left_inv := fun _ => Subtype.ext (eN.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (eN.apply_symm_apply _) }
    rw [blockDet_eq_det _ (B c) (B (c + 1)) e1' e2', blockDet_eq_det _ (B c) (B (c + 1)) e1' e2']
    have hEq := hcol_g c
    rw [blockDet_eq_det _ (colorClass col c) (colorClass col (c + 1)) e1 e2,
      blockDet_eq_det _ (colorClass col c) (colorClass col (c + 1)) e1 e2] at hEq
    exact hEq
  -- Pick `r₁ ∈ B 1`, `r₂ ∈ B 3`, `v_* ∈ (B 3).erase r₂`:
  have hB1_ne : (B 1).Nonempty := Finset.card_pos.mp (by rw [hB_card 1]; omega)
  have hB3_ne : (B 3).Nonempty := Finset.card_pos.mp (by rw [hB_card 3]; omega)
  rcases hB1_ne with ⟨r₁, hr₁⟩
  rcases hB3_ne with ⟨r₂, hr₂⟩
  have hB3e_card : ((B 3).erase r₂).card = s + 1 := by rw [Finset.card_erase_of_mem hr₂, hB_card 3]; omega
  rcases Finset.card_pos.mp (by rw [hB3e_card]; omega : 0 < ((B 3).erase r₂).card) with ⟨vstar, hvstar_e⟩
  have hvstar_ne_r₂ : vstar ≠ r₂ := (Finset.mem_erase.mp hvstar_e).1
  have hvstar_B3 : vstar ∈ B 3 := (Finset.mem_erase.mp hvstar_e).2
  let D₁ := (B 1).erase r₁
  let D₂ := ((B 3).erase r₂).erase vstar
  have hD₁_card : D₁.card = s + 1 := by rw [Finset.card_erase_of_mem hr₁, hB_card 1]; omega
  have hD₂_card : D₂.card = s := by rw [Finset.card_erase_of_mem hvstar_e, hB3e_card]; omega
  let eD₁ : Fin (s + 1) ≃ {v : Fin (4 * s + 8) // v ∈ D₁} := (Fintype.equivFinOfCardEq (by simp [hD₁_card])).symm
  let eD₂ : Fin s ≃ {v : Fin (4 * s + 8) // v ∈ D₂} := (Fintype.equivFinOfCardEq (by simp [hD₂_card])).symm
  -- Build coalescence tuples `a, tgt : Fin ((s + 1) + s) → Fin (4 * s + 8)`:
  let a : Fin ((s + 1) + s) → Fin (4 * s + 8) :=
    Fin.addCases (fun i => (eD₁ i).1) (fun j => (eD₂ j).1)
  let tgt : Fin ((s + 1) + s) → Fin (4 * s + 8) :=
    Fin.addCases (fun _ => r₁) (fun _ => r₂)
  have ha_inj : Function.Injective a := by
    intro i₁ i₂ h
    induction i₁ using Fin.addCases with
    | left x₁ =>
      induction i₂ using Fin.addCases with
      | left x₂ =>
        simp only [a, Fin.addCases_left] at h
        exact congrArg (Fin.castAdd s) (eD₁.injective (Subtype.ext h))
      | right y₂ =>
        simp only [a, Fin.addCases_left, Fin.addCases_right] at h
        exact absurd (h ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ y₂).2).2).2)
          (Finset.disjoint_left.mp (hB_disj 1 3 (by decide)) (Finset.mem_erase.mp (eD₁ x₁).2).2)
    | right y₁ =>
      induction i₂ using Fin.addCases with
      | left x₂ =>
        simp only [a, Fin.addCases_left, Fin.addCases_right] at h
        exact absurd (h ▸ (Finset.mem_erase.mp (eD₁ x₂).2).2)
          (Finset.disjoint_left.mp (hB_disj 3 1 (by decide)) (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ y₁).2).2).2)
      | right y₂ =>
        simp only [a, Fin.addCases_right] at h
        exact congrArg (Fin.natAdd (s + 1)) (eD₂.injective (Subtype.ext h))
  have hdisj_atgt : ∀ i j, a i ≠ tgt j := by
    intro i j
    induction i using Fin.addCases with
    | left x =>
      induction j using Fin.addCases with
      | left _ => simp only [a, tgt, Fin.addCases_left]; exact (Finset.mem_erase.mp (eD₁ x).2).1
      | right _ =>
        simp only [a, tgt, Fin.addCases_left, Fin.addCases_right]
        exact fun h => Finset.disjoint_left.mp (hB_disj 1 3 (by decide)) (Finset.mem_erase.mp (eD₁ x).2).2 (h ▸ hr₂)
    | right y =>
      induction j using Fin.addCases with
      | left _ =>
        simp only [a, tgt, Fin.addCases_left, Fin.addCases_right]
        exact fun h => Finset.disjoint_left.mp (hB_disj 3 1 (by decide))
          (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ y).2).2).2 (h ▸ hr₁)
      | right _ =>
        simp only [a, tgt, Fin.addCases_right]
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ y).2).2).1
  -- Define `V_rem` and `R = {v : V_rem // v ≠ r₁' ∧ v ≠ r₂'}` (`|R| = 2s + 5`):
  let V_rem := {v : Fin (4 * s + 8) // ∀ i : Fin ((s + 1) + s), v ≠ a i}
  let r₁' : V_rem := ⟨r₁, fun i => by simpa only [tgt, Fin.addCases_left] using (hdisj_atgt i (Fin.castAdd s ⟨0, by omega⟩)).symm⟩
  let r₂' : V_rem := ⟨r₂, fun i => by
    have hr₂_ne : ∀ i : Fin ((s + 1) + s), r₂ ≠ a i := fun i => by
      induction i using Fin.addCases with
      | left x =>
        simp only [a, Fin.addCases_left]
        exact fun h => Finset.disjoint_left.mp (hB_disj 3 1 (by decide)) hr₂ (h ▸ (Finset.mem_erase.mp (eD₁ x).2).2)
      | right y =>
        simp only [a, Fin.addCases_right]
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ y).2).2).1.symm
    exact hr₂_ne i⟩
  have hr₁₂' : r₁' ≠ r₂' := fun h => by
    have hval : r₁ = r₂ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp (hB_disj 1 3 (by decide)) hr₁ (hval ▸ hr₂)
  let R := {v : V_rem // v ≠ r₁' ∧ v ≠ r₂'}
  have hcardR : Fintype.card R = 2 * s + 5 := by
    let S_del : Finset (Fin (4 * s + 8)) := insert r₁ (insert r₂ (Finset.univ.image a))
    have hr₂_not : r₂ ∉ Finset.univ.image a := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi; exact r₂'.2 i hi.symm
    have hr₁_not : r₁ ∉ insert r₂ (Finset.univ.image a) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨fun h => hr₁₂' (Subtype.ext h), fun i hi => r₁'.2 i hi.symm⟩
    have hS_card : S_del.card = 2 * s + 3 := by
      rw [Finset.card_insert_of_notMem hr₁_not, Finset.card_insert_of_notMem hr₂_not,
        Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
      omega
    have heq : Fintype.card R = (Finset.univ \ S_del).card := by
      let e : R ≃ {v : Fin (4 * s + 8) // v ∈ Finset.univ \ S_del} :=
        { toFun := fun q => ⟨q.1.1, by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S_del, Finset.mem_insert,
              Finset.mem_image, not_or, not_exists]
            exact ⟨fun h => q.2.1 (Subtype.ext h), fun h => q.2.2 (Subtype.ext h), fun i h => q.1.2 i h.symm⟩⟩
          invFun := fun q => ⟨⟨q.1, fun i h => by
            have hnot := (Finset.mem_sdiff.mp q.2).2
            exact hnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)))⟩,
            fun h => (Finset.mem_sdiff.mp q.2).2 (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))),
            fun h => (Finset.mem_sdiff.mp q.2).2 (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_coe]
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hS_card]
    omega
  -- Membership of `B 0`, `B 2`, and `vstar` inside `R`:
  have hB02_mem : ∀ (c : ZMod 4), (c = 0 ∨ c = 2) → ∀ v ∈ B c,
      (∀ i : Fin ((s + 1) + s), v ≠ a i) ∧ v ≠ r₁ ∧ v ≠ r₂ := by
    intro c hc v hv
    have hd1 : c ≠ 1 := by rcases hc with rfl | rfl <;> decide
    have hd3 : c ≠ 3 := by rcases hc with rfl | rfl <;> decide
    refine ⟨fun i => ?_, fun h => Finset.disjoint_left.mp (hB_disj c 1 hd1) hv (h ▸ hr₁),
      fun h => Finset.disjoint_left.mp (hB_disj c 3 hd3) hv (h ▸ hr₂)⟩
    induction i using Fin.addCases with
    | left x =>
      simp only [a, Fin.addCases_left]
      exact fun h => Finset.disjoint_left.mp (hB_disj c 1 hd1) hv (h ▸ (Finset.mem_erase.mp (eD₁ x).2).2)
    | right y =>
      simp only [a, Fin.addCases_right]
      exact fun h => Finset.disjoint_left.mp (hB_disj c 3 hd3) hv (h ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ y).2).2).2)
  have hvstar_R_mem : (∀ i : Fin ((s + 1) + s), vstar ≠ a i) ∧ vstar ≠ r₁ ∧ vstar ≠ r₂ := by
    refine ⟨fun i => ?_,
      fun h => Finset.disjoint_left.mp (hB_disj 3 1 (by decide)) hvstar_B3 (h ▸ hr₁),
      hvstar_ne_r₂⟩
    induction i using Fin.addCases with
    | left x =>
      simp only [a, Fin.addCases_left]
      exact fun h => Finset.disjoint_left.mp (hB_disj 3 1 (by decide)) hvstar_B3 (h ▸ (Finset.mem_erase.mp (eD₁ x).2).2)
    | right y =>
      simp only [a, Fin.addCases_right]
      exact (Finset.mem_erase.mp (eD₂ y).2).1.symm
  let vstar_R : R := ⟨⟨vstar, hvstar_R_mem.1⟩, fun h => hvstar_R_mem.2.1 (congrArg Subtype.val h),
    fun h => hvstar_R_mem.2.2 (congrArg Subtype.val h)⟩
  -- Define `ind_rem` and `E₁` (for `H^{(1)}`) and `E₂` (for `Q_{2s + 5}`):
  let ind_rem : Fin ((s + 1) + s) → V_rem → ZMod 2 :=
    fun i q => if q.1 = tgt i then 0 else L.adj q.1 (a i) + L.adj q.1 (tgt i)
  let E₁ : Fin (s + 1) → R → ZMod 2 := fun c q => ind_rem (Fin.castAdd s c) q.1
  let E₂_flat : Fin (s * 2) → R → ZMod 2 :=
    fun k q => ind_rem (Fin.natAdd (s + 1) (finProdFinEquiv.symm k).1) q.1
  let sh₂_flat : Fin (s * 2) → ℕ := fun k => (finProdFinEquiv.symm k).2.1
  have hE₁_eq : ∀ (c : Fin (s + 1)) (q : R), E₁ c q = L.adj q.1.1 (eD₁ c).1 + L.adj q.1.1 r₁ := fun c q => by
    have hqr : q.1.1 ≠ r₁ := fun h => q.2.1 (Subtype.ext h)
    simp only [E₁, ind_rem, tgt, a, Fin.addCases_left, if_neg hqr]
  have hE₂_eq : ∀ (c : Fin s) (q : R),
      ind_rem (Fin.natAdd (s + 1) c) q.1 = L.adj q.1.1 (eD₂ c).1 + L.adj q.1.1 r₂ := fun c q => by
    have hqr : q.1.1 ≠ r₂ := fun h => q.2.2 (Subtype.ext h)
    simp only [ind_rem, tgt, a, Fin.addCases_right, if_neg hqr]
  -- Step 2a: Prove `∃ K₁ w₁, (HmatSq w₁ 2 E₁).det ≠ 0` via Theorem 1.6 (`B 0` and `B 2` are disjoint `(s + 2)`-bases)!
  let B0_R : Finset R := Finset.univ.filter (fun q : R => q.1.1 ∈ B 0)
  let B2_R : Finset R := Finset.univ.filter (fun q : R => q.1.1 ∈ B 2)
  let Bpair : Fin 2 → Finset R := fun m => if m = 0 then B0_R else B2_R
  have hBpair_disj : Pairwise (fun m l : Fin 2 => Disjoint (Bpair m) (Bpair l)) := by
    intro m l hne
    fin_cases m <;> fin_cases l
    · exact absurd rfl hne
    · rw [Finset.disjoint_left]; intro q h0 h2
      exact Finset.disjoint_left.mp (hB_disj 0 2 (by decide))
        (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h2).2
    · rw [Finset.disjoint_left]; intro q h2 h0
      exact Finset.disjoint_left.mp (hB_disj 2 0 (by decide))
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h0).2
    · exact absurd rfl hne
  have hB0_card : B0_R.card = s + 2 := by
    rw [← hB_card 0]
    refine Finset.card_bij (fun q _ => q.1.1) (fun _ hq => (Finset.mem_filter.mp hq).2)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) (fun v hv => ?_)
    have hmem := hB02_mem 0 (Or.inl rfl) v hv
    exact ⟨⟨⟨v, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hB2_card : B2_R.card = s + 2 := by
    rw [← hB_card 2]
    refine Finset.card_bij (fun q _ => q.1.1) (fun _ hq => (Finset.mem_filter.mp hq).2)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) (fun v hv => ?_)
    have hmem := hB02_mem 2 (Or.inr rfl) v hv
    exact ⟨⟨⟨v, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hBpair_card : ∀ m : Fin 2, (Bpair m).card = (s + 1) + 1 := fun m => by
    fin_cases m
    · simpa [Bpair] using hB0_card
    · simpa [Bpair] using hB2_card
  have hbasis₁ : ∀ m : Fin 2, AffColIndep (fun c (q : {v : R // v ∈ Bpair m}) => E₁ c q.1) := fun m => by
    fin_cases m
    · have hind := affColIndep_of_gInd_eq_one L (B 0) (B 1) (hB_disj 0 1 (by decide))
        (hB_card 0) (hB_card 1) (hB_g 0) r₁ hr₁ eD₁
      intro c α hrel
      refine hind c α fun v => ?_
      have hmem := hB02_mem 0 (Or.inl rfl) v.1 v.2
      let q : R := ⟨⟨v.1, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩
      simpa only [hE₁_eq] using hrel ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
    · have h21 : blockDet (Matrix.of L.adj) (B 2) (B 1) + blockDet (Matrix.of (fun u v => L.adj v u)) (B 2) (B 1) = 1 := by
        rw [g_symm_finset L (B 2) (B 1) (by rw [hB_card 2, hB_card 1])]; exact hB_g 1
      have hind := affColIndep_of_gInd_eq_one L (B 2) (B 1) (hB_disj 2 1 (by decide))
        (hB_card 2) (hB_card 1) h21 r₁ hr₁ eD₁
      intro c α hrel
      refine hind c α fun v => ?_
      have hmem := hB02_mem 2 (Or.inr rfl) v.1 v.2
      let q : R := ⟨⟨v.1, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩
      simpa only [hE₁_eq] using hrel ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
  have hwit₁ := det_HmatSq_ne_zero_of_disjoint_bases (by omega : 1 ≤ s + 1) (by omega : 1 ≤ 2)
    E₁ Bpair hBpair_disj hBpair_card hbasis₁
  -- Step 2b: Prove `∃ K₂ w₂, (codimBdyMat L_R w₂ (L_{·, r₂}) (2s + 1) (2s) E₂_flat sh₂_flat).det ≠ 0`
  -- via `block_tri_t_infty_reduction` (Step 4) + `codim2_bdy_inf_reduction` (Step 3)!
  let L_R := inducedTournament (inducedTournament L (fun v => ∀ i : Fin ((s + 1) + s), v ≠ a i))
    (fun v => v ≠ r₁' ∧ v ≠ r₂')
  let R' := {q : R // q ≠ vstar_R}
  have hcardR' : Fintype.card R' = (2 * s + 1) + 3 := by
    have h1 : Fintype.card R' = (Finset.univ.erase vstar_R).card := by
      rw [Fintype.card_subtype]; congr 1; ext q; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardR]; omega
  -- Every `q ∈ R'` lies in `B 0` or `B 2` (disjointly)!
  have hR'_part : ∀ q : R', q.1.1.1 ∈ B 0 ∨ q.1.1.1 ∈ B 2 := fun q => by
    let u := eN.symm q.1.1.1
    have hu_eq : eN u = q.1.1.1 := eN.apply_symm_apply _
    have hcu : col u = 0 ∨ col u = 1 ∨ col u = 2 ∨ col u = 3 := by
      generalize col u = z; revert z; decide
    rcases hcu with hc | hc | hc | hc
    · exact Or.inl (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hu_eq⟩)
    · exfalso
      have hB1 : q.1.1.1 ∈ B 1 := Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hu_eq⟩
      by_cases hr : q.1.1.1 = r₁
      · exact q.1.2.1 (Subtype.ext hr)
      · have hD1 : q.1.1.1 ∈ D₁ := Finset.mem_erase.mpr ⟨hr, hB1⟩
        exact q.1.1.2 (Fin.castAdd s (eD₁.symm ⟨q.1.1.1, hD1⟩)) (by simp [a])
    · exact Or.inr (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hu_eq⟩)
    · exfalso
      have hB3 : q.1.1.1 ∈ B 3 := Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hu_eq⟩
      by_cases hr : q.1.1.1 = r₂
      · exact q.1.2.2 (Subtype.ext hr)
      · by_cases hv : q.1.1.1 = vstar
        · exact q.2 (Subtype.ext (Subtype.ext hv))
        · have hD2 : q.1.1.1 ∈ D₂ := Finset.mem_erase.mpr ⟨hv, Finset.mem_erase.mpr ⟨hr, hB3⟩⟩
          exact q.1.1.2 (Fin.natAdd (s + 1) (eD₂.symm ⟨q.1.1.1, hD2⟩)) (by simp [a])
  -- Partition `R'` by `P0 q := q.1.1.1 ∈ B 0` (`A0 ≃ B 0`, `B0 ≃ B 2`, both of size `s + 2`):
  let P0 : R' → Prop := fun q => q.1.1.1 ∈ B 0
  let A0 := {q : R' // P0 q}
  let B0 := {q : R' // ¬ P0 q}
  let hA0_eq : A0 ≃ {v : Fin (4 * s + 8) // v ∈ B 0} :=
    { toFun := fun x => ⟨x.1.1.1.1, x.2⟩
      invFun := fun v =>
        have hmem := hB02_mem 0 (Or.inl rfl) v.1 v.2
        have hvne : v.1 ≠ vstar := fun h => Finset.disjoint_left.mp (hB_disj 0 3 (by decide)) v.2 (h ▸ hvstar_B3)
        ⟨⟨⟨⟨v.1, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩,
          fun h => hvne (congrArg (fun z : R => z.1.1) h)⟩, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let hB0_eq : B0 ≃ {v : Fin (4 * s + 8) // v ∈ B 2} :=
    { toFun := fun y => ⟨y.1.1.1.1, (hR'_part y.1).resolve_left y.2⟩
      invFun := fun v =>
        have hmem := hB02_mem 2 (Or.inr rfl) v.1 v.2
        have hvne : v.1 ≠ vstar := fun h => Finset.disjoint_left.mp (hB_disj 2 3 (by decide)) v.2 (h ▸ hvstar_B3)
        have hnot0 : v.1 ∉ B 0 := fun h => Finset.disjoint_left.mp (hB_disj 0 2 (by decide)) h v.2
        ⟨⟨⟨⟨v.1, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩,
          fun h => hvne (congrArg (fun z : R => z.1.1) h)⟩, hnot0⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hA0_card : Fintype.card A0 = (s + 1) + 1 := by rw [Fintype.card_congr hA0_eq, Fintype.card_coe, hB_card 0]
  have hB0_card : Fintype.card B0 = s + 2 := by rw [Fintype.card_congr hB0_eq, Fintype.card_coe, hB_card 2]
  -- Equivalence `eB3e : Fin (s + 1) ≃ (B 3).erase r₂` listing `D₂` then `vstar`:
  let eB3e : Fin (s + 1) ≃ {v : Fin (4 * s + 8) // v ∈ (B 3).erase r₂} :=
    { toFun := Fin.lastCases ⟨vstar, hvstar_e⟩ (fun j => ⟨(eD₂ j).1, (Finset.mem_erase.mp (eD₂ j).2).2⟩)
      invFun := fun v => if h : v.1 = vstar then Fin.last s else (eD₂.symm ⟨v.1, Finset.mem_erase.mpr ⟨h, v.2⟩⟩).castSucc
      left_inv := fun i => Fin.lastCases (by simp) (fun j => by
        have hne : (eD₂ j).1 ≠ vstar := (Finset.mem_erase.mp (eD₂ j).2).1
        simp [hne]) i
      right_inv := fun v => by
        by_cases h : v.1 = vstar
        · simp [h]; exact Subtype.ext h.symm
        · simp [h] }
  -- Degree-0 columns `C₀ : Fin (s + 1) → R' → ZMod 2` (`T_{D₂}` then `T_{vstar}`) and degree-1 columns `C₁ : Fin s → R' → ZMod 2` (`T_{D₂}`):
  let C₀ : Fin (s + 1) → R' → ZMod 2 := fun i q => L.adj q.1.1.1 (eB3e i).1 + L.adj q.1.1.1 r₂
  let C₁ : Fin s → R' → ZMod 2 := fun j q => L.adj q.1.1.1 (eD₂ j).1 + L.adj q.1.1.1 r₂
  -- `AffColIndep` of `C₀` on `A0` (from `g(B 0, B 3) = 1`) and of `C₁` on `B0` (from `g(B 2, B 3) = 1`):
  have hC0_indep : AffColIndep (fun i (x : A0) => C₀ i x.1) := by
    have h03 : blockDet (Matrix.of L.adj) (B 0) (B 3) + blockDet (Matrix.of (fun u v => L.adj v u)) (B 0) (B 3) = 1 := by
      rw [g_symm_finset L (B 0) (B 3) (by rw [hB_card 0, hB_card 3])]; exact hB_g 3
    have hind := affColIndep_of_gInd_eq_one L (B 0) (B 3) (hB_disj 0 3 (by decide))
      (hB_card 0) (hB_card 3) h03 r₂ hr₂ eB3e
    intro c α hrel
    refine hind c α fun v => ?_
    simpa only [C₀, hA0_eq, Equiv.coe_fn_symm_mk] using hrel (hA0_eq.symm v)
  have hC1_indep : AffColIndep (fun j (y : B0) => C₁ j y.1) := by
    have hind_full := affColIndep_of_gInd_eq_one L (B 2) (B 3) (hB_disj 2 3 (by decide))
      (hB_card 2) (hB_card 3) (hB_g 2) r₂ hr₂ eB3e
    have hind_B0 : AffColIndep (fun i (y : B0) => C₀ i y.1) := fun c α hrel =>
      hind_full c α fun v => by simpa only [C₀, hB0_eq, Equiv.coe_fn_symm_mk] using hrel (hB0_eq.symm v)
    let f : Fin s ↪ Fin (s + 1) := ⟨Fin.castSucc, Fin.castSucc_injective s⟩
    have hsub := affColIndep_comp_inj (fun i (y : B0) => C₀ i y.1) hind_B0 f
    have hEq : (fun j (y : B0) => C₀ (f j) y.1) = (fun j (y : B0) => C₁ j y.1) := by
      funext j y; simp [C₀, C₁, f, eB3e]
    rwa [hEq] at hsub
  -- Build `wA : A0 → GenField (2s + 4) (ZMod 2)` and `wB : B0 → GenField (2s + 4) (ZMod 2)`!
  let _ : CharP (GenField (2 * s + 4) (ZMod 2)) 2 := charP_genField_zmod2 (2 * s + 4)
  let eA0_fin : Fin (s + 2) ≃ A0 := (Fintype.equivFinOfCardEq hA0_card).symm
  let eB0_fin : Fin (s + 2) ≃ B0 := (Fintype.equivFinOfCardEq hB0_card).symm
  let ιA : A0 ↪ Fin (2 * s + 4) :=
    ⟨fun x => ⟨(eA0_fin.symm x).1, by omega⟩, fun x₁ x₂ h => eA0_fin.symm.injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  let ιB : B0 ↪ Fin (2 * s + 4) :=
    ⟨fun y => ⟨(s + 2) + (eB0_fin.symm y).1, by omega⟩,
     fun y₁ y₂ h => eB0_fin.symm.injective (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))⟩
  let wA : A0 → GenField (2 * s + 4) (ZMod 2) := fun x => genNodes (2 * s + 4) (ZMod 2) (ιA x)
  let wB : B0 → GenField (2 * s + 4) (ZMod 2) := fun y => genNodes (2 * s + 4) (ZMod 2) (ιB y)
  have hwA_inj : Function.Injective wA := (genNodes_injective _ _).comp ιA.injective
  have hwB_inj : Function.Injective wB := (genNodes_injective _ _).comp ιB.injective
  have hwB_ne : ∀ y : B0, wB y ≠ 0 := fun y => genNodes_zmod2_ne_zero (2 * s + 4) (ιB y)
  have hTL_ne : (hankelBorderMat wA (s + 1) (fun c x => C₀ c x.1)).det ≠ 0 :=
    det_hankelBorder_ne_zero eA0_fin hwA_inj _ hC0_indep
  have hBR_ne : (hankelBorderMat wB s (fun c y => C₁ c y.1)).det ≠ 0 := by
    by_cases hs0 : s = 0
    · subst hs0; rw [Matrix.det_isEmpty]; exact one_ne_zero
    · rw [det_hankelBorderMat_eq_det_HmatSq]
      have hwitB := det_WtildeE_ne_zero s (by omega) B0 (by omega) (fun c y => C₁ c y.1) hC1_indep
      have hB_emb := @HmatSq_embed_genField B0 _ _ s 1 (fun c y => C₁ c y.1) hwitB (2 * s + 4) ιB
      have hfunB : (fun y : B0 => genNodes (2 * s + 4) (ZMod 2) (ιB y)) = wB := rfl
      rw [hfunB] at hB_emb; exact hB_emb
  -- Step 4 (`block_tri_t_infty_reduction`): produces `wR' : R' → RatFunc (GenField (2s + 4) (ZMod 2))` with `det H_{2s+1} ≠ 0`!
  rcases block_tri_t_infty_reduction P0 hA0_card hB0_card (by omega) C₀ C₁ wA hwA_inj wB hwB_inj hwB_ne hTL_ne hBR_ne with
    ⟨wR', hwR', hH_split_ne⟩
  -- Relate `splitHankelMat wR' (s + 1) s C₀ C₁` to `codim2LimitMat wR' (2s + 1) E₂_flat' sh₂_flat T_{vstar}` via column permutation!
  let eCol_Hd : (Fin (2 * s + 1 - 1) ⊕ Unit) ≃ Fin (2 * s + 1) :=
    (Equiv.sumCongr (finCongr (by omega : 2 * s + 1 - 1 = s * 2)) (Equiv.refl Unit)).trans
      { toFun := fun
          | Sum.inl k =>
              let cm := finProdFinEquiv.symm k
              if cm.2 = 0 then ⟨cm.1.1, by omega⟩ else ⟨(s + 1) + cm.1.1, by omega⟩
          | Sum.inr () => ⟨s, by omega⟩
        invFun := fun i =>
          if h1 : i.1 < s then Sum.inl (finProdFinEquiv (⟨i.1, h1⟩, 0))
          else if h2 : i.1 = s then Sum.inr ()
          else Sum.inl (finProdFinEquiv (⟨i.1 - (s + 1), by omega⟩, 1))
        left_inv := fun
          | Sum.inl k => by
              dsimp only
              have hcm : (finProdFinEquiv.symm k).2 = 0 ∨ (finProdFinEquiv.symm k).2 = 1 := by
                generalize (finProdFinEquiv.symm k).2 = b; fin_cases b <;> simp
              rcases hcm with h0 | h1
              · simp only [h0, ↓reduceIte, (finProdFinEquiv.symm k).1.2, dite_true]
                congr 1; apply Equiv.injective finProdFinEquiv.symm
                simp only [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext rfl) h0.symm
              · have hne0 : (finProdFinEquiv.symm k).2 ≠ 0 := by rw [h1]; decide
                have hlt : ¬ ((s + 1) + (finProdFinEquiv.symm k).1.1 < s) := by omega
                have hne : (s + 1) + (finProdFinEquiv.symm k).1.1 ≠ s := by omega
                simp only [if_neg hne0, dif_neg hlt, dif_neg hne]
                congr 1; apply Equiv.injective finProdFinEquiv.symm
                simp only [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext (by dsimp; omega)) h1.symm
          | Sum.inr () => by simp
        right_inv := fun i => by
          by_cases h1 : i.1 < s
          · simp [h1]
          · by_cases h2 : i.1 = s
            · simp [h2]; exact Fin.ext h2.symm
            · simp only [dif_neg h1, dif_neg h2, Equiv.symm_apply_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
              exact Fin.ext (by dsimp only; omega) }
  have hHd_eq :
      (codim2LimitMat wR' (2 * s + 1)
        (fun c (x : R') => E₂_flat (finCongr (by omega : 2 * s + 1 - 1 = s * 2) c) x.1)
        (fun c => sh₂_flat (finCongr (by omega : 2 * s + 1 - 1 = s * 2) c))
        (fun x => L_R.adj x.1 vstar_R + L.adj x.1.1.1 r₂)).reindex (Equiv.refl _) eCol_Hd =
      ((splitHankelMat wR' (s + 1) s C₀ C₁).reindex (Equiv.refl _) finSumFinEquiv).reindex
        (finCongr (by omega : (s + 1) + s = 2 * s + 1)) (finCongr (by omega : (s + 1) + s = 2 * s + 1)) := by
    ext r j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
      codim2LimitMat, splitHankelMat, Matrix.of_apply]
    have hrv : ((finCongr (by omega : (s + 1) + s = 2 * s + 1)).symm r).1 = r.1 := rfl
    by_cases h1 : j.1 < s
    · have he : eCol_Hd.symm j = Sum.inl ((finCongr (by omega : 2 * s + 1 - 1 = s * 2)).symm (finProdFinEquiv (⟨j.1, h1⟩, 0))) := by
        simp [eCol_Hd, h1]
      have hf : finSumFinEquiv.symm ((finCongr (by omega : (s + 1) + s = 2 * s + 1)).symm j) = Sum.inl ⟨j.1, by omega⟩ := by
        apply finSumFinEquiv.injective; simp only [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finSumFinEquiv])
      rw [he, hf]
      refine Finset.sum_congr rfl fun x _ => by
        simp only [Equiv.apply_symm_apply, E₂_flat, sh₂_flat, Equiv.symm_apply_apply, hE₂_eq,
          Fin.val_zero, add_zero, hrv, C₀, eB3e, Equiv.coe_fn_mk]
        have hlt : (⟨j.1, by omega⟩ : Fin (s + 1)) = (⟨j.1, h1⟩ : Fin s).castSucc := rfl
        rw [hlt, Fin.lastCases_castSucc]
    · by_cases h2 : j.1 = s
      · have he : eCol_Hd.symm j = Sum.inr () := by simp [eCol_Hd, h2]
        have hf : finSumFinEquiv.symm ((finCongr (by omega : (s + 1) + s = 2 * s + 1)).symm j) = Sum.inl (Fin.last s) := by
          apply finSumFinEquiv.injective; simp only [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finSumFinEquiv, h2])
        rw [he, hf]
        refine Finset.sum_congr rfl fun x _ => by
          simp only [L_R, inducedTournament, vstar_R, hrv, C₀, eB3e, Equiv.coe_fn_mk, Fin.lastCases_last]
      · have he : eCol_Hd.symm j = Sum.inl ((finCongr (by omega : 2 * s + 1 - 1 = s * 2)).symm (finProdFinEquiv (⟨j.1 - (s + 1), by omega⟩, 1))) := by
          simp [eCol_Hd, h1, h2]
        have hf : finSumFinEquiv.symm ((finCongr (by omega : (s + 1) + s = 2 * s + 1)).symm j) = Sum.inr ⟨j.1 - (s + 1), by omega⟩ := by
          apply finSumFinEquiv.injective; simp only [Equiv.apply_symm_apply]
          exact Fin.ext (by simp [finSumFinEquiv]; omega)
        rw [he, hf]
        refine Finset.sum_congr rfl fun x _ => by
          simp only [Equiv.apply_symm_apply, E₂_flat, sh₂_flat, Equiv.symm_apply_apply, hE₂_eq,
            Fin.val_one, hrv, C₁]
  have hHd_ne :
      ((codim2LimitMat wR' (2 * s + 1)
        (fun c (x : R') => E₂_flat (finCongr (by omega : 2 * s + 1 - 1 = s * 2) c) x.1)
        (fun c => sh₂_flat (finCongr (by omega : 2 * s + 1 - 1 = s * 2) c))
        (fun x => L_R.adj x.1 vstar_R + L.adj x.1.1.1 r₂)).reindex (Equiv.refl _) eCol_Hd).det ≠ 0 := by
    rw [hHd_eq, Matrix.det_reindex_self]
    exact hH_split_ne
  -- Step 3 (`codim2_bdy_inf_reduction`): produces `wR_Q : R → RatFunc ...` with `det Q_{2s + 5} ≠ 0`!
  rcases codim2_bdy_inf_reduction L_R (fun q => L.adj q.1.1 r₂) (by omega : 1 ≤ 2 * s + 1)
    vstar_R hcardR'
    (fun c q => E₂_flat (finCongr (by omega : 2 * s + 1 - 1 = s * 2) c) q)
    (fun c => sh₂_flat (finCongr (by omega : 2 * s + 1 - 1 = s * 2) c))
    (fun c => by have := (finProdFinEquiv.symm (finCongr (by omega : 2 * s + 1 - 1 = s * 2) c)).2.2; dsimp [sh₂_flat]; omega)
    wR' hwR' eCol_Hd hHd_ne with ⟨wR_Q, hwR_Q, hQ_det_pre⟩
  -- Reindex `codimBdyMat` border cols from `Fin (2s + 1 - 1)` to `Fin (s * 2)`!
  have hQ_wit : ∃ (K₀ : Type) (_ : Field K₀) (_ : CharP K₀ 2) (w₀ : R → K₀),
      Function.Injective w₀ ∧
      (codimBdyMat L_R w₀ (fun q => L.adj q.1.1 r₂) (2 * s + 1) (s * 2) E₂_flat sh₂_flat).det ≠ 0 := by
    refine ⟨RatFunc (RatFunc (GenField (2 * s + 4) (ZMod 2))), inferInstance, inferInstance, wR_Q, hwR_Q, ?_⟩
    let eBdr : (Fin (2 * s + 1 + 1) ⊕ Fin (2 * s + 1 - 1)) ≃ (Fin (2 * s + 1 + 1) ⊕ Fin (s * 2)) :=
      Equiv.sumCongr (Equiv.refl _) (finCongr (by omega))
    have hEq : codimBdyMat L_R wR_Q (fun q => L.adj q.1.1 r₂) (2 * s + 1) (s * 2) E₂_flat sh₂_flat =
        (codimBdyMat L_R wR_Q (fun q => L.adj q.1.1 r₂) (2 * s + 1) (2 * s + 1 - 1)
          (fun c q => E₂_flat (finCongr (by omega : 2 * s + 1 - 1 = s * 2) c) q)
          (fun c => sh₂_flat (finCongr (by omega : 2 * s + 1 - 1 = s * 2) c))).reindex eBdr eBdr := by
      ext x y
      rcases x with a | c <;> rcases y with b | c' <;>
        simp [codimBdyMat, genBorderColMat, eBdr]
    rw [hEq, Matrix.det_reindex_self]; exact hQ_det_pre
  -- Step 2c: Embed BOTH `H^{(1)}` AND `Q_{2s + 5}` into ONE shared `GenField (2s + 7) (ZMod 2)`!
  let Ntot := 2 * s + 7
  let _ : CharP (GenField Ntot (ZMod 2)) 2 := charP_genField_zmod2 Ntot
  let eR : R ≃ Fin (2 * s + 5) := (Fintype.equivFin R).trans (finCongr hcardR)
  let ιR : R ↪ Fin Ntot :=
    ⟨fun q => ⟨(eR q).1, by omega⟩, fun q₁ q₂ h => eR.injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  let w0G : R → GenField Ntot (ZMod 2) := fun q => genNodes Ntot (ZMod 2) (ιR q)
  have hw0G : Function.Injective w0G := (genNodes_injective Ntot (ZMod 2)).comp ιR.injective
  let α₁ : GenField Ntot (ZMod 2) := genNodes Ntot (ZMod 2) ⟨2 * s + 5, by omega⟩
  let α₂ : GenField Ntot (ZMod 2) := genNodes Ntot (ZMod 2) ⟨2 * s + 6, by omega⟩
  have hα₁_ne : α₁ ≠ 0 := genNodes_zmod2_ne_zero Ntot ⟨2 * s + 5, by omega⟩
  have hα₂_ne : α₂ ≠ 0 := genNodes_zmod2_ne_zero Ntot ⟨2 * s + 6, by omega⟩
  have hα₁₂_ne : α₁ ≠ α₂ := fun h => by
    have := congrArg Fin.val (genNodes_injective Ntot (ZMod 2) h); simp at this
  have hH₁G : (HmatSq w0G 2 E₁).det ≠ 0 := by
    have h := @HmatSq_embed_genField R _ _ (s + 1) 2 E₁ hwit₁ Ntot ιR
    have hfun : (fun q : R => genNodes Ntot (ZMod 2) (ιR q)) = w0G := rfl
    rw [hfun] at h; exact h
  have hQG : (codimBdyMat L_R w0G (fun q => L.adj q.1.1 r₂) (2 * s + 1) (s * 2) E₂_flat sh₂_flat).det ≠ 0 := by
    have h := codimBdyMat_embed_genField L_R (fun q => L.adj q.1.1 r₂) E₂_flat sh₂_flat hQ_wit ιR
    have hfun : (genNodes Ntot (ZMod 2) ∘ ιR) = w0G := rfl
    rw [hfun] at h; exact h
  -- Step 2d: Apply `two_target_split_box_limit_asym` → `genBordered_multi_coalesce` → `biform_nondeg_of_b3_det_ne_zero`!
  let delta_rem : Fin ((s + 1) + s) → Fin ((s + 1) + s) → ZMod 2 :=
    fun i₁ i₂ => if tgt i₁ = tgt i₂ then 0 else
      L.adj (a i₁) (a i₂) + L.adj (a i₁) (tgt i₂) + L.adj (tgt i₁) (a i₂) + L.adj (tgt i₁) (tgt i₂)
  have hsplit := @two_target_split_box_limit_asym V_rem (GenField Ntot (ZMod 2)) _ _ inferInstance
    (charP_genField_zmod2 Ntot) (inducedTournament L (fun v => ∀ i : Fin ((s + 1) + s), v ≠ a i))
    s s r₁' r₂' hr₁₂' hcardR ind_rem
    (fun c => by simp only [ind_rem, tgt, r₁', Fin.addCases_left, ↓reduceIte])
    (fun c => by simp only [ind_rem, tgt, r₂', Fin.addCases_right, ↓reduceIte])
    delta_rem w0G hw0G α₁ α₂ hα₁_ne hα₂_ne hα₁₂_ne hH₁G hQG
  rcases hsplit with ⟨w1, hw1, hdet1⟩
  have hanc_eq : (Fin.addCases (fun _ => r₁') (fun _ => r₂') : Fin ((s + 1) + s) → V_rem) =
      fun i => ⟨tgt i, fun j => (hdisj_atgt j i).symm⟩ := by
    funext i
    induction i using Fin.addCases with
    | left c => apply Subtype.ext; simp only [tgt, r₁', Fin.addCases_left]
    | right c => apply Subtype.ext; simp only [tgt, r₂', Fin.addCases_right]
  rw [hanc_eq] at hdet1
  have hmulti := genBordered_multi_coalesce L (2 * s + 1) 2 ((s + 1) + s) a tgt ha_inj hdisj_atgt
    ⟨RatFunc (GenField Ntot (ZMod 2)), inferInstance, inferInstance, w1, hw1, hdet1⟩
  rcases hmulti with ⟨K2, _, _, w2, hw2, hdet2⟩
  have hd_eq : (2 * s + 1) + ((s + 1) + s) = 4 * s + 3 - 1 := by omega
  rw [hd_eq, genBorderedMat_k0_det_eq_b3Mat] at hdet2
  have hb3 := (b3_gen_and_rat_of_char2_witness L ⟨K2, inferInstance, inferInstance, w2, hw2, hdet2⟩).1
  exact biform_nondeg_of_b3_det_ne_zero (by omega) (by omega) (by omega) L hb3

end Theorem122

/-! ### Section 3: Lemma 2.1 (`b1_b3_discrepancy_lemma`), Codim-4 → Codim-2 Limit, & Theorem 1.23 -/

section Theorem123

/-- Helper: given `M : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)` with `M.det = 1`,
for any subset of columns we have `M *ᵥ x = 0 → x = 0` and `x ᵥ* M = 0 → x = 0`. -/
lemma zmod2_det_one_mulVec_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hM : M.det = 1) {x : Fin n → ZMod 2} (hx : M *ᵥ x = 0) : x = 0 := by
  have hu : IsUnit M.det := by rw [hM]; exact isUnit_one
  have := congrArg (M⁻¹ *ᵥ ·) hx
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec, Matrix.mulVec_zero] at this

/-- Helper: in `ZMod 2`, any nonzero vector has some coordinate equal to `1`. -/
lemma zmod2_exists_eq_one {α : Type*} [Fintype α] {x : α → ZMod 2} (hx : x ≠ 0) :
    ∃ i : α, x i = 1 := by
  by_contra h
  push Not at h
  apply hx; funext i
  have hz2 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  exact hz2 (x i) (h i)

/-- **Lemma 2.1 (`b1_b3_discrepancy_lemma`, 100% Pure Math):**
Let `s ≥ 1`, `B₁, B₃` be disjoint `(s + 2)`-subsets of `V`, `r₂ ∉ B₁ ∪ B₃`, and `D_all` (`|D_all| = s`)
be disjoint from `B₁ ∪ B₃ ∪ {r₂}` with `eD : Fin s ≃ D_all`.
Assume `[1 | T_{D_all} | L_{·, r₂}]` is invertible on BOTH `B₁` and `B₃`.
Then there exist `u ∈ B₁ ∪ B₃`, a partition `(B₁ ∪ B₃).erase u = A ⊔ B` (`|A| = s + 2, |B| = s + 1`),
and `vstar ∈ D_all` such that:
1. `[1 | T_{D_all} | L_{·, u} + L_{·, r₂}]` is affinely independent on `A`, AND
2. `[1 | T_{D_all \ {vstar}}]` is affinely independent on `B`! -/
theorem b1_b3_discrepancy_lemma {V : Type} [Fintype V] [DecidableEq V]
    (L : Tournament V) {s : ℕ} (hs : 1 ≤ s)
    (B₁ B₃ D_all : Finset V) (r₂ : V)
    (hB₁ : B₁.card = s + 2) (hB₃ : B₃.card = s + 2) (hD : D_all.card = s)
    (h13 : Disjoint B₁ B₃)
    (eD : Fin s ≃ {v : V // v ∈ D_all})
    (hInd₁ : AffColIndep (fun (i : Fin (s + 1)) (x : {v : V // v ∈ B₁}) =>
      Fin.lastCases (L.adj x.1 r₂) (fun j => L.adj x.1 (eD j).1 + L.adj x.1 r₂) i))
    (hInd₃ : AffColIndep (fun (i : Fin (s + 1)) (x : {v : V // v ∈ B₃}) =>
      Fin.lastCases (L.adj x.1 r₂) (fun j => L.adj x.1 (eD j).1 + L.adj x.1 r₂) i)) :
    ∃ (u : V) (A B : Finset V) (vstar : V) (_ : vstar ∈ D_all)
      (eD₂ : Fin (s - 1) ≃ {v : V // v ∈ D_all.erase vstar}),
      u ∈ B₁ ∪ B₃ ∧ u ∉ A ∧ u ∉ B ∧ Disjoint A B ∧ A ∪ B = (B₁ ∪ B₃).erase u ∧
      A.card = s + 2 ∧ B.card = s + 1 ∧
      AffColIndep (fun (i : Fin (s + 1)) (x : {v : V // v ∈ A}) =>
        Fin.lastCases (L.adj x.1 u + L.adj x.1 r₂) (fun j => L.adj x.1 (eD j).1 + L.adj x.1 r₂) i) ∧
      AffColIndep (fun (j : Fin (s - 1)) (y : {v : V // v ∈ B}) =>
        L.adj y.1 (eD₂ j).1 + L.adj y.1 r₂) := by
  -- Define `code x : Fin (s + 1) → ZMod 2` (`0 ↦ 1`, `j.succ ↦ L_{x, eD j} + L_{x, r₂}`):
  let code : V → Fin (s + 1) → ZMod 2 := fun x =>
    Fin.cases 1 (fun j => L.adj x (eD j).1 + L.adj x r₂)
  -- Helper: Condition (2) holds automatically for EVERY `B = B₃.erase w` (`w ∈ B₃`)!
  have hcond2 : ∀ w ∈ B₃, ∃ (vstar : V) (hvstar : vstar ∈ D_all)
      (eD₂ : Fin (s - 1) ≃ {v : V // v ∈ D_all.erase vstar}),
      AffColIndep (fun (j : Fin (s - 1)) (y : {v : V // v ∈ B₃.erase w}) =>
        L.adj y.1 (eD₂ j).1 + L.adj y.1 r₂) := by
    intro w hw
    -- `code|_{B₃}` has full column rank `s + 1` (from `hInd₃`):
    have hcode₃_inj : ∀ x : Fin (s + 1) → ZMod 2, (∀ v ∈ B₃, dotProduct (code v) x = 0) → x = 0 := by
      intro x hx
      have hrel : ∀ v : {v : V // v ∈ B₃},
          (∑ i : Fin (s + 1), (Fin.lastCases (0 : ZMod 2) (fun j => x j.succ) i) *
            Fin.lastCases (L.adj v.1 r₂) (fun j => L.adj v.1 (eD j).1 + L.adj v.1 r₂) i) + x 0 = 0 := fun v => by
        have hv := hx v.1 v.2
        simp only [dotProduct, Fin.sum_univ_succ, code, Fin.cases_zero, Fin.cases_succ, one_mul] at hv
        rw [Fin.sum_univ_castSucc, Fin.lastCases_last, zero_mul, add_zero]
        have hsum : (∑ j : Fin s, Fin.lastCases (0 : ZMod 2) (fun j => x j.succ) j.castSucc *
            Fin.lastCases (L.adj v.1 r₂) (fun j => L.adj v.1 (eD j).1 + L.adj v.1 r₂) j.castSucc) =
            ∑ j : Fin s, (L.adj v.1 (eD j).1 + L.adj v.1 r₂) * x j.succ :=
          Finset.sum_congr rfl fun j _ => by simp only [Fin.lastCases_castSucc]; ring
        rw [hsum, add_comm]; exact hv
      rcases hInd₃ _ (x 0) hrel with ⟨hc0, hα0⟩
      funext i
      refine Fin.cases hα0 (fun j => ?_) i
      simpa only [Fin.lastCases_castSucc, Pi.zero_apply] using hc0 j.castSucc
    -- Any two nonzero vectors in `ker(code|_{B₃.erase w})` must be EQUAL (dim ≤ 1)!
    have hker_uniq : ∀ x₁ x₂ : Fin (s + 1) → ZMod 2,
        (∀ v ∈ B₃.erase w, dotProduct (code v) x₁ = 0) →
        (∀ v ∈ B₃.erase w, dotProduct (code v) x₂ = 0) →
        x₁ ≠ 0 → x₂ ≠ 0 → x₁ = x₂ := by
      intro x₁ x₂ h1 h2 hx1 hx2
      have hw1 : dotProduct (code w) x₁ = 1 := by
        by_contra hne
        have h0 : dotProduct (code w) x₁ = 0 := by generalize dotProduct (code w) x₁ = z at hne ⊢; revert z hne; decide
        exact hx1 (hcode₃_inj x₁ fun v hv => if hvw : v = w then hvw ▸ h0 else h1 v (Finset.mem_erase.mpr ⟨hvw, hv⟩))
      have hw2 : dotProduct (code w) x₂ = 1 := by
        by_contra hne
        have h0 : dotProduct (code w) x₂ = 0 := by generalize dotProduct (code w) x₂ = z at hne ⊢; revert z hne; decide
        exact hx2 (hcode₃_inj x₂ fun v hv => if hvw : v = w then hvw ▸ h0 else h2 v (Finset.mem_erase.mpr ⟨hvw, hv⟩))
      have h12 : x₁ + x₂ = 0 := hcode₃_inj (x₁ + x₂) fun v hv => by
        rw [dotProduct_add]
        by_cases hvw : v = w
        · rw [hvw, hw1, hw2]; decide
        · rw [h1 v (Finset.mem_erase.mpr ⟨hvw, hv⟩), h2 v (Finset.mem_erase.mpr ⟨hvw, hv⟩), add_zero]
      funext i
      have hi := congrFun h12 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      generalize x₁ i = a at hi ⊢; generalize x₂ i = b at hi ⊢; revert a b hi; decide
    -- Pick `j₀ : Fin s`: if `∃ x ≠ 0` in `ker(code|_{B₃.erase w})`, pick `j₀` with `x j₀.succ = 1`; else `⟨0, hs⟩`!
    have hex_j0 : ∃ j₀ : Fin s, ∀ y : Fin (s + 1) → ZMod 2,
        (∀ v ∈ B₃.erase w, dotProduct (code v) y = 0) → y j₀.succ = 0 → y = 0 := by
      by_cases hker : ∃ x : Fin (s + 1) → ZMod 2, x ≠ 0 ∧ ∀ v ∈ B₃.erase w, dotProduct (code v) x = 0
      · rcases hker with ⟨x, hx_ne, hx_ker⟩
        -- `x` must have some `j₀ : Fin s` with `x j₀.succ = 1` (since `B₃.erase w` is nonempty, `1_B ≠ 0`)!
        have hex_succ : ∃ j₀ : Fin s, x j₀.succ = 1 := by
          by_contra hno; push Not at hno
          have hsucc0 : ∀ j : Fin s, x j.succ = 0 := fun j => by
            have := hno j; generalize x j.succ = z at this ⊢; revert z this; decide
          have hx0 : x 0 = 1 := by
            rcases zmod2_exists_eq_one hx_ne with ⟨i, hi⟩
            refine Fin.cases (fun h => h) (fun j h => ?_) i hi
            rw [hsucc0 j] at h; exact absurd h (by decide)
          have hB_ne : (B₃.erase w).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw, hB₃]; omega)
          rcases hB_ne with ⟨v, hv⟩
          have hv0 := hx_ker v hv
          simp only [dotProduct, Fin.sum_univ_succ, code, Fin.cases_zero, Fin.cases_succ, hsucc0,
            mul_zero, Finset.sum_const_zero, add_zero, one_mul, hx0] at hv0
          exact one_ne_zero hv0
        rcases hex_succ with ⟨j₀, hj₀⟩
        refine ⟨j₀, fun y hy hyj => ?_⟩
        by_contra hy_ne
        have heq := hker_uniq y x hy hx_ker hy_ne hx_ne
        rw [heq, hj₀] at hyj; exact one_ne_zero hyj
      · push Not at hker
        refine ⟨⟨0, by omega⟩, fun y hy _ => ?_⟩
        by_contra hy_ne; exact (hker y hy_ne).elim fun v hv => hv.2 (hy v hv.1)
    rcases hex_j0 with ⟨j₀, hj₀⟩
    let vstar := (eD j₀).1
    have hvstar : vstar ∈ D_all := (eD j₀).2
    have hcard_D2 : (D_all.erase vstar).card = s - 1 := by rw [Finset.card_erase_of_mem hvstar, hD]
    let eD₂ : Fin (s - 1) ≃ {v : V // v ∈ D_all.erase vstar} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_D2)).symm
    refine ⟨vstar, hvstar, eD₂, ?_⟩
    intro c α hrel
    let y : Fin (s + 1) → ZMod 2 := Fin.cases α fun j =>
      if hj : (eD j).1 = vstar then 0 else c (eD₂.symm ⟨(eD j).1, Finset.mem_erase.mpr ⟨hj, (eD j).2⟩⟩)
    have hyj0 : y j₀.succ = 0 := by simp [y, vstar]
    have hy_ker : ∀ v ∈ B₃.erase w, dotProduct (code v) y = 0 := fun v hv => by
      have hrv := hrel ⟨v, hv⟩
      simp only [dotProduct, Fin.sum_univ_succ, code, y, Fin.cases_zero, Fin.cases_succ, one_mul]
      have hsum : (∑ j : Fin s, (L.adj v (eD j).1 + L.adj v r₂) *
          if hj : (eD j).1 = vstar then 0 else c (eD₂.symm ⟨(eD j).1, Finset.mem_erase.mpr ⟨hj, (eD j).2⟩⟩)) =
          ∑ k : Fin (s - 1), c k * (L.adj v (eD₂ k).1 + L.adj v r₂) := by
        rw [← Finset.sum_filter_of_ne (p := fun j : Fin s => (eD j).1 ≠ vstar) (fun j _ hne => by
          by_cases hj : (eD j).1 = vstar
          · exact absurd (by simp [hj]) hne
          · exact hj)]
        refine Finset.sum_bij (fun j hj => eD₂.symm ⟨(eD j).1, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2, (eD j).2⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ h1 j₂ h2 heq => by
            have := congrArg (fun k => (eD₂ k).1) heq
            simp only [Equiv.apply_symm_apply] at this
            exact eD.injective (Subtype.ext this))
          (fun k _ => ⟨eD.symm ⟨(eD₂ k).1, (Finset.mem_erase.mp (eD₂ k).2).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_erase.mp (eD₂ k).2).1⟩,
            by apply eD₂.injective; apply Subtype.ext; simp⟩)
          (fun j hj => by
            have hne : (eD j).1 ≠ vstar := (Finset.mem_filter.mp hj).2
            rw [dif_neg hne]; simp only [Equiv.apply_symm_apply]; ring)
      rw [hsum, add_comm]; exact hrv
    have hy0 := hj₀ y hy_ker hyj0
    refine ⟨fun k => ?_, by simpa [y] using congrFun hy0 0⟩
    let j := eD.symm ⟨(eD₂ k).1, (Finset.mem_erase.mp (eD₂ k).2).2⟩
    have hj_ne : (eD j).1 ≠ vstar := by simpa [j] using (Finset.mem_erase.mp (eD₂ k).2).1
    have h1 := congrFun hy0 j.succ
    simp only [y, Fin.cases_succ, dif_neg hj_ne, Pi.zero_apply] at h1
    have hk_eq : eD₂.symm ⟨(eD j).1, Finset.mem_erase.mpr ⟨hj_ne, (eD j).2⟩⟩ = k := by
      apply eD₂.injective; apply Subtype.ext; simp [j]
    rwa [hk_eq] at h1
  -- Now construct the unique nonzero left-kernel vector `c₁ : B₁ → ZMod 2` of `code|_{B₁}` via `M₁⁻¹`!
  let eB₁ : Fin (s + 2) ≃ {v : V // v ∈ B₁} := (Fintype.equivFinOfCardEq (by simp [hB₁])).symm
  let M₁ : Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2) :=
    augF2Mat eB₁ (fun i x => Fin.lastCases (L.adj x.1 r₂) (fun j => L.adj x.1 (eD j).1 + L.adj x.1 r₂) i)
  have hM₁_det : M₁.det = 1 := augF2Mat_det_eq_one_of_affColIndep eB₁ _ hInd₁
  have hM₁_unit : IsUnit M₁.det := by rw [hM₁_det]; exact isUnit_one
  let c₁ : Fin (s + 2) → ZMod 2 := fun i => M₁⁻¹ (Fin.last (s + 1)) i
  have hc₁_mul : c₁ ᵥ* M₁ = Pi.single (Fin.last (s + 1)) 1 := by
    funext col
    have h1 := congrArg (fun X => X (Fin.last (s + 1)) col) (Matrix.nonsing_inv_mul M₁ hM₁_unit)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [Matrix.vecMul, dotProduct, c₁, Pi.single_apply]
    simpa only [eq_comm] using h1
  have hc₁_one : (∑ i : Fin (s + 2), c₁ i) = 0 := by
    have h0 := congrFun hc₁_mul 0
    have hne : (Fin.last (s + 1) : Fin (s + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
    simp only [Matrix.vecMul, dotProduct, M₁, augF2Mat, Matrix.of_apply, Fin.cases_zero, mul_one,
      Pi.single_apply, if_neg hne.symm] at h0
    exact h0
  have hc₁_code : ∀ k : Fin (s + 1), (∑ i : Fin (s + 2), c₁ i * code (eB₁ i).1 k) = 0 := fun k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [code, Fin.cases_zero, mul_one]; exact hc₁_one
    · have hj := congrFun hc₁_mul j.castSucc.succ
      have hne : j.castSucc.succ ≠ Fin.last (s + 1) := by intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [Matrix.vecMul, dotProduct, M₁, augF2Mat, Matrix.of_apply, Fin.cases_succ,
        Fin.lastCases_castSucc, Pi.single_apply, if_neg hne] at hj
      simpa only [code, Fin.cases_succ] using hj
  have hc₁_r₂ : (∑ i : Fin (s + 2), c₁ i * L.adj (eB₁ i).1 r₂) = 1 := by
    have hl := congrFun hc₁_mul (Fin.last (s + 1))
    have hlast : (Fin.last (s + 1) : Fin (s + 2)) = (Fin.last s).succ := rfl
    simp only [Matrix.vecMul, dotProduct, M₁, augF2Mat, Matrix.of_apply, hlast, Fin.cases_succ,
      Fin.lastCases_last, Pi.single_apply, ↓reduceIte] at hl
    exact hl
  -- Case 1 vs Case 2!
  by_cases hcase1 : ∃ w ∈ B₃, (∑ i : Fin (s + 2), c₁ i * (L.adj (eB₁ i).1 w + L.adj (eB₁ i).1 r₂)) = 1
  · -- **Case 1:** Pick `u = w, A = B₁, B = B₃.erase w`!
    rcases hcase1 with ⟨w, hw, hdot⟩
    rcases hcond2 w hw with ⟨vstar, hvstar, eD₂, hIndB⟩
    have hw_not1 : w ∉ B₁ := Finset.disjoint_right.mp h13 hw
    refine ⟨w, B₁, B₃.erase w, vstar, hvstar, eD₂, Finset.mem_union_right _ hw, hw_not1,
      Finset.notMem_erase w B₃, Finset.disjoint_of_subset_right (Finset.erase_subset w B₃) h13, ?_,
      hB₁, by rw [Finset.card_erase_of_mem hw, hB₃]; omega, ?_, hIndB⟩
    · ext v; simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (h1 | ⟨hne, h3⟩)
        · exact ⟨fun h => hw_not1 (h ▸ h1), Or.inl h1⟩
        · exact ⟨hne, Or.inr h3⟩
      · rintro ⟨hne, h1 | h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hne, h3⟩
    · intro c α hrel
      -- Dot `hrel` with `c₁` to force `c (Fin.last s) = 0`!
      have hβ0 : c (Fin.last s) = 0 := by
        have hsum0 : (∑ i : Fin (s + 2), c₁ i * ((∑ k : Fin (s + 1), c k *
            Fin.lastCases (L.adj (eB₁ i).1 w + L.adj (eB₁ i).1 r₂) (fun j => L.adj (eB₁ i).1 (eD j).1 + L.adj (eB₁ i).1 r₂) k) + α)) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hrel (eB₁ i), mul_zero]
        have hsplit0 : (∑ i : Fin (s + 2), c₁ i * ((∑ k : Fin (s + 1), c k *
            Fin.lastCases (L.adj (eB₁ i).1 w + L.adj (eB₁ i).1 r₂) (fun j => L.adj (eB₁ i).1 (eD j).1 + L.adj (eB₁ i).1 r₂) k) + α)) =
            (∑ i : Fin (s + 2), c₁ i * ∑ j : Fin s, c j.castSucc * (L.adj (eB₁ i).1 (eD j).1 + L.adj (eB₁ i).1 r₂)) +
            (∑ i : Fin (s + 2), c₁ i * (c (Fin.last s) * (L.adj (eB₁ i).1 w + L.adj (eB₁ i).1 r₂))) +
            (∑ i : Fin (s + 2), c₁ i) * α := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_castSucc, Fin.lastCases_last]
          have hsj : (∑ j : Fin s, c j.castSucc * Fin.lastCases (L.adj (eB₁ i).1 w + L.adj (eB₁ i).1 r₂)
              (fun j => L.adj (eB₁ i).1 (eD j).1 + L.adj (eB₁ i).1 r₂) j.castSucc) =
              ∑ j : Fin s, c j.castSucc * (L.adj (eB₁ i).1 (eD j).1 + L.adj (eB₁ i).1 r₂) :=
            Finset.sum_congr rfl fun j _ => by simp only [Fin.lastCases_castSucc]
          rw [hsj]; ring
        rw [hsplit0, hc₁_one, zero_mul, add_zero] at hsum0
        have hfirst : (∑ i : Fin (s + 2), c₁ i * ∑ j : Fin s, c j.castSucc * (L.adj (eB₁ i).1 (eD j).1 + L.adj (eB₁ i).1 r₂)) = 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hj := hc₁_code j.succ
          simp only [code, Fin.cases_succ] at hj
          calc
            (∑ i : Fin (s + 2), c₁ i * (c j.castSucc * (L.adj (eB₁ i).1 (eD j).1 + L.adj (eB₁ i).1 r₂)))
              = c j.castSucc * ∑ i : Fin (s + 2), c₁ i * (L.adj (eB₁ i).1 (eD j).1 + L.adj (eB₁ i).1 r₂) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [hj, mul_zero]
        have hsec : (∑ i : Fin (s + 2), c₁ i * (c (Fin.last s) * (L.adj (eB₁ i).1 w + L.adj (eB₁ i).1 r₂))) = c (Fin.last s) := by
          calc
            _ = c (Fin.last s) * ∑ i : Fin (s + 2), c₁ i * (L.adj (eB₁ i).1 w + L.adj (eB₁ i).1 r₂) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = c (Fin.last s) := by rw [hdot, mul_one]
        rw [hfirst, hsec, zero_add] at hsum0; exact hsum0
      -- Now plug `c (Fin.last s) = 0` into `hInd₁`!
      have hrel' : ∀ x : {v : V // v ∈ B₁},
          (∑ k : Fin (s + 1), c k * Fin.lastCases (L.adj x.1 r₂) (fun j => L.adj x.1 (eD j).1 + L.adj x.1 r₂) k) + α = 0 := fun x => by
        have hx := hrel x
        rw [Fin.sum_univ_castSucc] at hx ⊢
        simp only [Fin.lastCases_last, hβ0, zero_mul, add_zero, Fin.lastCases_castSucc] at hx ⊢
        exact hx
      exact hInd₁ c α hrel'
  · -- **Case 2:** `∀ w ∈ B₃, ∑ i, c₁ i * (L_{eB₁ i, w} + L_{eB₁ i, r₂}) = 0`, so `∑ i, c₁ i * L_{eB₁ i, w} = 1`!
    push Not at hcase1
    have hsum_w : ∀ w ∈ B₃, (∑ i : Fin (s + 2), c₁ i * L.adj (eB₁ i).1 w) = 1 := fun w hw => by
      have h0 : (∑ i : Fin (s + 2), c₁ i * (L.adj (eB₁ i).1 w + L.adj (eB₁ i).1 r₂)) = 0 := by
        have hne := hcase1 w hw
        generalize (∑ i : Fin (s + 2), c₁ i * (L.adj (eB₁ i).1 w + L.adj (eB₁ i).1 r₂)) = z at hne ⊢
        revert z hne; decide
      simp_rw [mul_add, Finset.sum_add_distrib] at h0
      rw [hc₁_r₂] at h0
      generalize (∑ i : Fin (s + 2), c₁ i * L.adj (eB₁ i).1 w) = z at h0 ⊢; revert z h0; decide
    -- Show by contradiction that `∃ u_idx : Fin (s + 2)` (`c₁ u_idx = 1`) and `w ∈ B₃` where Condition (1) holds on `(B₁.erase u) ∪ {w}`!
    have hex_uw : ∃ (u_idx : Fin (s + 2)) (w : V) (_ : w ∈ B₃), c₁ u_idx = 1 ∧
        AffColIndep (fun (i : Fin (s + 1)) (x : {v : V // v ∈ insert w (B₁.erase (eB₁ u_idx).1)}) =>
          Fin.lastCases (L.adj x.1 (eB₁ u_idx).1 + L.adj x.1 r₂)
            (fun j => L.adj x.1 (eD j).1 + L.adj x.1 r₂) i) := by
      by_contra hno
      push Not at hno
      -- For each `i₀` with `c₁ i₀ = 1`, `code|_{B₁ \ {eB₁ i₀}}` is invertible, defining `ℓ i₀ : Fin (s + 1) → ZMod 2`!
      have hcode_sub_inv : ∀ i₀ : Fin (s + 2), c₁ i₀ = 1 →
          ∃ ℓ : Fin (s + 1) → ZMod 2,
            (∀ i : Fin (s + 2), i ≠ i₀ → dotProduct (code (eB₁ i).1) ℓ = L.adj (eB₁ i).1 (eB₁ i₀).1 + L.adj (eB₁ i).1 r₂) ∧
            (∀ w ∈ B₃, dotProduct (code w) ℓ = L.adj w (eB₁ i₀).1 + L.adj w r₂) := by
        intro i₀ hi₀
        let eSub : Fin (s + 1) ≃ {i : Fin (s + 2) // i ≠ i₀} :=
          (Fintype.equivFinOfCardEq (by
            have : Fintype.card {i : Fin (s + 2) // i ≠ i₀} = (Finset.univ.erase i₀).card := by
              rw [Fintype.card_subtype]; congr 1; ext x; simp
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)).symm
        let Csub : Matrix (Fin (s + 1)) (Fin (s + 1)) (ZMod 2) :=
          Matrix.of fun r k => code (eB₁ (eSub r).1).1 k
        have hCsub_det : Csub.det = 1 := by
          have hne : Csub.det ≠ 0 := by
            intro h0
            -- Left kernel `v ᵥ* Csub = 0` (`v ≠ 0`) extends by `0` at `i₀` to a left-kernel vector of `code|_{B₁}`!
            have hT0 : Csubᵀ.det = 0 := by rwa [Matrix.det_transpose]
            rcases Matrix.exists_mulVec_eq_zero_iff.mpr hT0 with ⟨v, hv_ne, hv0⟩
            let v' : Fin (s + 2) → ZMod 2 := fun i => if h : i = i₀ then 0 else v (eSub.symm ⟨i, h⟩)
            have hv'_M1 : ∀ k : Fin (s + 1), (v' ᵥ* M₁) k.castSucc = 0 := fun k => by
              have hk := congrFun hv0 k
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Csub, Matrix.of_apply, Pi.zero_apply] at hk
              simp only [Matrix.vecMul, dotProduct]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              simp only [v', ↓reduceDIte, zero_mul, zero_add]
              have hsum : (∑ i ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀,
                  (if h : i = i₀ then 0 else v (eSub.symm ⟨i, h⟩)) * M₁ i k.castSucc) =
                  ∑ r : Fin (s + 1), code (eB₁ (eSub r).1).1 k * v r := by
                refine Finset.sum_bij (fun i hi => eSub.symm ⟨i, (Finset.mem_erase.mp hi).1⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun i₁ h1 i₂ h2 heq => by
                    have := congrArg (fun r => (eSub r).1) heq
                    simpa using this)
                  (fun r _ => ⟨(eSub r).1, Finset.mem_erase.mpr ⟨(eSub r).2, Finset.mem_univ _⟩, by simp⟩)
                  (fun i hi => by
                    have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hi).1
                    rw [dif_neg hne_i]
                    have hM_eq : M₁ i k.castSucc = code (eB₁ i).1 k := by
                      refine Fin.cases ?_ (fun j => ?_) k
                      · simp [M₁, augF2Mat, code]
                      · simp [M₁, augF2Mat, code, Fin.castSucc_succ]
                    rw [hM_eq]; simp only [Equiv.apply_symm_apply]; ring)
              rw [hsum]; exact hk
            -- So `v' ᵥ* M₁ = α • Pi.single (Fin.last (s + 1)) 1` where `α = (v' ᵥ* M₁) (Fin.last (s + 1))`!
            let α := (v' ᵥ* M₁) (Fin.last (s + 1))
            have hv'_eq : v' = α • c₁ := by
              have hmul : (v' + α • c₁) ᵥ* M₁ = 0 := by
                rw [Matrix.add_vecMul, Matrix.smul_vecMul, hc₁_mul]
                funext col
                refine Fin.lastCases ?_ (fun k => ?_) col
                · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul,
                    mul_one, Pi.zero_apply, α]
                  generalize (v' ᵥ* M₁) (Fin.last (s + 1)) = z; revert z; decide
                · have hne : k.castSucc ≠ Fin.last (s + 1) := by intro h; have := congrArg Fin.val h; simp at this; omega
                  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, if_neg hne, smul_eq_mul,
                    mul_zero, add_zero, Pi.zero_apply, hv'_M1 k]
              have h0 := congrArg (· ᵥ* M₁⁻¹) hmul
              rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M₁ hM₁_unit, Matrix.vecMul_one, Matrix.zero_vecMul] at h0
              funext i; have hi := congrFun h0 i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
              generalize v' i = a at hi ⊢; generalize α * c₁ i = b at hi ⊢; revert a b hi; decide
            have hα0 : α = 0 := by
              have hi := congrFun hv'_eq i₀
              simp only [v', ↓reduceDIte, Pi.smul_apply, smul_eq_mul, hi₀, mul_one] at hi
              exact hi.symm
            apply hv_ne; funext r
            have hr := congrFun hv'_eq (eSub r).1
            simp only [v', dif_neg (eSub r).2, hα0, zero_smul, Pi.zero_apply] at hr
            simpa only [Subtype.coe_eta, Equiv.symm_apply_apply, Pi.zero_apply] using hr
          generalize Csub.det = z at hne ⊢; revert z hne; decide
        have hCsub_unit : IsUnit Csub.det := by rw [hCsub_det]; exact isUnit_one
        let rhs : Fin (s + 1) → ZMod 2 := fun r => L.adj (eB₁ (eSub r).1).1 (eB₁ i₀).1 + L.adj (eB₁ (eSub r).1).1 r₂
        let ℓ : Fin (s + 1) → ZMod 2 := Csub⁻¹ *ᵥ rhs
        have hCsub_ℓ : Csub *ᵥ ℓ = rhs := by
          dsimp only [ℓ]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Csub hCsub_unit, Matrix.one_mulVec]
        refine ⟨ℓ, fun i hi => ?_, fun w hw => ?_⟩
        · have hr := congrFun hCsub_ℓ (eSub.symm ⟨i, hi⟩)
          simpa only [Matrix.mulVec, Csub, Matrix.of_apply, rhs, Equiv.apply_symm_apply] using hr
        · -- Failure of `AffColIndep` on `insert w (B₁.erase (eB₁ i₀).1)` gives nonzero `(c, α)`!
          have hfail := hno i₀ w hw hi₀
          unfold AffColIndep at hfail
          push Not at hfail
          rcases hfail with ⟨c, α, hrel, hnz⟩
          let γ : Fin (s + 1) → ZMod 2 := Fin.cases α (fun j => c j.castSucc)
          let β : ZMod 2 := c (Fin.last s)
          have hrel_code : ∀ v ∈ insert w (B₁.erase (eB₁ i₀).1),
              dotProduct (code v) γ + β * (L.adj v (eB₁ i₀).1 + L.adj v r₂) = 0 := fun v hv => by
            have hrv := hrel ⟨v, hv⟩
            rw [Fin.sum_univ_castSucc, Fin.lastCases_last] at hrv
            simp only [dotProduct, Fin.sum_univ_succ, code, γ, Fin.cases_zero, Fin.cases_succ, one_mul, β]
            have hsum : (∑ j : Fin s, (L.adj v (eD j).1 + L.adj v r₂) * c j.castSucc) =
                ∑ j : Fin s, c j.castSucc * Fin.lastCases (L.adj v (eB₁ i₀).1 + L.adj v r₂)
                  (fun j => L.adj v (eD j).1 + L.adj v r₂) j.castSucc :=
              Finset.sum_congr rfl fun j _ => by simp only [Fin.lastCases_castSucc]; ring
            rw [hsum]; calc
              α + (∑ j : Fin s, c j.castSucc * Fin.lastCases (L.adj v (eB₁ i₀).1 + L.adj v r₂)
                  (fun j => L.adj v (eD j).1 + L.adj v r₂) j.castSucc) +
                c (Fin.last s) * (L.adj v (eB₁ i₀).1 + L.adj v r₂)
                = ((∑ j : Fin s, c j.castSucc * Fin.lastCases (L.adj v (eB₁ i₀).1 + L.adj v r₂)
                    (fun j => L.adj v (eD j).1 + L.adj v r₂) j.castSucc) +
                  c (Fin.last s) * (L.adj v (eB₁ i₀).1 + L.adj v r₂)) + α := by ring
              _ = 0 := hrv
          -- `β` must be `1` (otherwise `Csub *ᵥ γ = 0` ⇒ `γ = 0`, contradicting `hnz`)!
          have hβ1 : β = 1 := by
            by_contra hne
            have hβ0 : β = 0 := by generalize β = z at hne ⊢; revert z hne; decide
            have hCγ : Csub *ᵥ γ = 0 := by
              funext r
              have hmem : (eB₁ (eSub r).1).1 ∈ insert w (B₁.erase (eB₁ i₀).1) :=
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => (eSub r).2 (eB₁.injective (Subtype.ext h)), (eB₁ _).2⟩)
              have hr := hrel_code _ hmem
              rw [hβ0, zero_mul, add_zero] at hr
              exact hr
            have hγ0 := zmod2_det_one_mulVec_eq_zero hCsub_det hCγ
            have hα0 : α = 0 := by simpa [γ] using congrFun hγ0 0
            have hc0 : ∀ i : Fin (s + 1), c i = 0 := fun i =>
              Fin.lastCases hβ0 (fun j => by simpa [γ] using congrFun hγ0 j.succ) i
            exact hnz hc0 hα0
          -- Since `β = 1`, `Csub *ᵥ γ = rhs`, hence `γ = ℓ`, and evaluating at `w` gives `code w · ℓ = L_{w, u} + L_{w, r₂}`!
          have hγ_eq : γ = ℓ := by
            have hCγ : Csub *ᵥ (γ + ℓ) = 0 := by
              rw [Matrix.mulVec_add, hCsub_ℓ]
              funext r
              have hmem : (eB₁ (eSub r).1).1 ∈ insert w (B₁.erase (eB₁ i₀).1) :=
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => (eSub r).2 (eB₁.injective (Subtype.ext h)), (eB₁ _).2⟩)
              have hr := hrel_code _ hmem
              rw [hβ1, one_mul] at hr
              exact hr
            have h0 := zmod2_det_one_mulVec_eq_zero hCsub_det hCγ
            funext k; have hk := congrFun h0 k
            simp only [Pi.add_apply, Pi.zero_apply] at hk
            generalize γ k = a at hk ⊢; generalize ℓ k = b at hk ⊢; revert a b hk; decide
          have hw_rel := hrel_code w (Finset.mem_insert_self w _)
          rw [hγ_eq, hβ1, one_mul] at hw_rel
          generalize dotProduct (code w) ℓ = a at hw_rel ⊢
          generalize (L.adj w (eB₁ i₀).1 + L.adj w r₂) = b at hw_rel ⊢
          revert a b hw_rel; decide
      -- Define `ℓ_fn i : Fin (s + 1) → ZMod 2` (`= (hcode_sub_inv i hi).choose` if `c₁ i = 1`, else `0`):
      let ℓ_fn : Fin (s + 2) → Fin (s + 1) → ZMod 2 := fun i =>
        if h : c₁ i = 1 then (hcode_sub_inv i h).choose else 0
      -- Let `ℓ_sum := ∑ i, c₁ i • ℓ_fn i`. Show `dotProduct (code w) ℓ_sum = 1` for ALL `w ∈ B₃`!
      let ℓ_sum : Fin (s + 1) → ZMod 2 := fun k => ∑ i : Fin (s + 2), c₁ i * ℓ_fn i k
      have hℓ_B3 : ∀ w ∈ B₃, dotProduct (code w) ℓ_sum = 1 := fun w hw => by
        have h1 : dotProduct (code w) ℓ_sum = ∑ i : Fin (s + 2), c₁ i * dotProduct (code w) (ℓ_fn i) := by
          simp only [dotProduct, ℓ_sum, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
        rw [h1]
        have h2 : (∑ i : Fin (s + 2), c₁ i * dotProduct (code w) (ℓ_fn i)) =
            ∑ i : Fin (s + 2), c₁ i * (L.adj w (eB₁ i).1 + L.adj w r₂) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : c₁ i = 1
          · simp only [ℓ_fn, dif_pos hi, (hcode_sub_inv i hi).choose_spec.2 w hw]
          · have hi0 : c₁ i = 0 := by generalize c₁ i = z at hi ⊢; revert z hi; decide
            simp [hi0]
        rw [h2]
        have hflip : ∀ i : Fin (s + 2), L.adj w (eB₁ i).1 = L.adj (eB₁ i).1 w + 1 := fun i => by
          have hne : w ≠ (eB₁ i).1 := fun h => Finset.disjoint_right.mp h13 hw (h ▸ (eB₁ i).2)
          have hc := L.complete w (eB₁ i).1 hne
          generalize L.adj w (eB₁ i).1 = a at hc ⊢; generalize L.adj (eB₁ i).1 w = b at hc ⊢
          revert a b hc; decide
        simp_rw [hflip, mul_add, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul, hc₁_one,
          zero_mul, add_zero, hsum_w w hw]
      -- Since `code|_{B₃}` has full column rank `s + 1`, `ℓ_sum = Pi.single 0 1`!
      have hℓ_eq_e0 : ℓ_sum = Pi.single 0 1 := by
        have hdiff : ∀ v ∈ B₃, dotProduct (code v) (ℓ_sum + Pi.single 0 1) = 0 := fun v hv => by
          rw [dotProduct_add, hℓ_B3 v hv]
          have he0 : dotProduct (code v) (Pi.single 0 1) = 1 := by rw [dotProduct_single, mul_one]; rfl
          rw [he0]; decide
        -- Use `hInd₃` to conclude `ℓ_sum + Pi.single 0 1 = 0`!
        let d := ℓ_sum + Pi.single 0 1
        have hd0 : d = 0 := by
          have hrel : ∀ v : {v : V // v ∈ B₃},
              (∑ i : Fin (s + 1), (Fin.lastCases (0 : ZMod 2) (fun j => d j.succ) i) *
                Fin.lastCases (L.adj v.1 r₂) (fun j => L.adj v.1 (eD j).1 + L.adj v.1 r₂) i) + d 0 = 0 := fun v => by
            have hv := hdiff v.1 v.2
            simp only [dotProduct, Fin.sum_univ_succ, code, Fin.cases_zero, Fin.cases_succ, one_mul] at hv
            rw [Fin.sum_univ_castSucc, Fin.lastCases_last, zero_mul, add_zero]
            have hsum : (∑ j : Fin s, Fin.lastCases (0 : ZMod 2) (fun j => d j.succ) j.castSucc *
                Fin.lastCases (L.adj v.1 r₂) (fun j => L.adj v.1 (eD j).1 + L.adj v.1 r₂) j.castSucc) =
                ∑ j : Fin s, (L.adj v.1 (eD j).1 + L.adj v.1 r₂) * d j.succ :=
              Finset.sum_congr rfl fun j _ => by simp only [Fin.lastCases_castSucc]; ring
            rw [hsum, add_comm]; exact hv
          rcases hInd₃ _ (d 0) hrel with ⟨hc0, hα0⟩
          funext k; refine Fin.cases hα0 (fun j => by simpa only [Fin.lastCases_castSucc, Pi.zero_apply] using hc0 j.castSucc) k
        funext k; have hk := congrFun hd0 k
        simp only [d, Pi.add_apply, Pi.zero_apply] at hk
        generalize ℓ_sum k = a at hk ⊢; generalize (Pi.single 0 (1 : ZMod 2) : Fin (s + 1) → ZMod 2) k = b at hk ⊢
        revert a b hk; decide
      -- Now pick any `i₀` with `c₁ i₀ = 1` (exists since `hc₁_r₂ = 1`) and derive `1 = 0`!
      have hc₁_ne : c₁ ≠ 0 := fun h => by simp [h] at hc₁_r₂
      rcases zmod2_exists_eq_one hc₁_ne with ⟨i₀, hi₀⟩
      have h1_eq : dotProduct (code (eB₁ i₀).1) ℓ_sum = 1 := by
        rw [hℓ_eq_e0, dotProduct_single, mul_one]; rfl
      have h0_eq : dotProduct (code (eB₁ i₀).1) ℓ_sum = 0 := by
        have hsplit : dotProduct (code (eB₁ i₀).1) ℓ_sum =
            c₁ i₀ * dotProduct (code (eB₁ i₀).1) (ℓ_fn i₀) +
            ∑ i ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ i * dotProduct (code (eB₁ i₀).1) (ℓ_fn i) := by
          rw [Finset.add_sum_erase Finset.univ (fun i => c₁ i * dotProduct (code (eB₁ i₀).1) (ℓ_fn i)) (Finset.mem_univ i₀)]
          simp only [dotProduct, ℓ_sum, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
        -- Express `code (eB₁ i₀)` as `∑_{j ≠ i₀} c₁ j • code (eB₁ j)` (from `hc₁_code`)!
        have hcode_i0 : ∀ k : Fin (s + 1),
            code (eB₁ i₀).1 k = ∑ j ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ j * code (eB₁ j).1 k := fun k => by
          have hk := hc₁_code k
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, one_mul] at hk
          generalize code (eB₁ i₀).1 k = a at hk ⊢
          generalize (∑ j ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ j * code (eB₁ j).1 k) = b at hk ⊢
          revert a b hk; decide
        have hself : dotProduct (code (eB₁ i₀).1) (ℓ_fn i₀) =
            ∑ j ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ j * (L.adj (eB₁ j).1 (eB₁ i₀).1 + L.adj (eB₁ j).1 r₂) := by
          calc
            dotProduct (code (eB₁ i₀).1) (ℓ_fn i₀)
              = ∑ k : Fin (s + 1), (∑ j ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ j * code (eB₁ j).1 k) * ℓ_fn i₀ k :=
                Finset.sum_congr rfl fun k _ => by rw [hcode_i0 k]
            _ = ∑ j ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ j * dotProduct (code (eB₁ j).1) (ℓ_fn i₀) := by
                simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => by
                  simp only [dotProduct, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by ring
            _ = _ := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
                simp only [ℓ_fn, dif_pos hi₀, (hcode_sub_inv i₀ hi₀).choose_spec.1 j hne]
        have hother : (∑ i ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ i * dotProduct (code (eB₁ i₀).1) (ℓ_fn i)) =
            ∑ i ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ i * (L.adj (eB₁ i₀).1 (eB₁ i).1 + L.adj (eB₁ i₀).1 r₂) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          by_cases hci : c₁ i = 1
          · simp only [ℓ_fn, dif_pos hci, (hcode_sub_inv i hci).choose_spec.1 i₀ hne.symm]
          · have hci0 : c₁ i = 0 := by generalize c₁ i = z at hci ⊢; revert z hci; decide
            simp [hci0]
        rw [hsplit, hi₀, one_mul, hself, hother, ← Finset.sum_add_distrib]
        have hsum_er : (∑ i ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ i) = 1 := by
          have h := hc₁_one
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀] at h
          generalize (∑ i ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ i) = z at h ⊢; revert z h; decide
        have hpair : ∀ i ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀,
            c₁ i * (L.adj (eB₁ i).1 (eB₁ i₀).1 + L.adj (eB₁ i).1 r₂) +
            c₁ i * (L.adj (eB₁ i₀).1 (eB₁ i).1 + L.adj (eB₁ i₀).1 r₂) =
            c₁ i + c₁ i * L.adj (eB₁ i).1 r₂ + c₁ i * L.adj (eB₁ i₀).1 r₂ := fun i hi => by
          have hne : (eB₁ i).1 ≠ (eB₁ i₀).1 := fun h => (Finset.mem_erase.mp hi).1 (eB₁.injective (Subtype.ext h))
          have hcomp := L.complete (eB₁ i).1 (eB₁ i₀).1 hne
          calc
            _ = c₁ i * (L.adj (eB₁ i).1 (eB₁ i₀).1 + L.adj (eB₁ i₀).1 (eB₁ i).1) +
                  c₁ i * L.adj (eB₁ i).1 r₂ + c₁ i * L.adj (eB₁ i₀).1 r₂ := by ring
            _ = _ := by rw [hcomp, mul_one]
        rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_er,
          ← Finset.sum_mul, hsum_er, one_mul]
        have hr2_er : (∑ i ∈ (Finset.univ : Finset (Fin (s + 2))).erase i₀, c₁ i * L.adj (eB₁ i).1 r₂) +
            L.adj (eB₁ i₀).1 r₂ = 1 := by
          have h := hc₁_r₂
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, one_mul, add_comm] at h
          exact h
        rw [add_assoc, hr2_er]; decide
      rw [h1_eq] at h0_eq; exact one_ne_zero h0_eq
    -- Extract `(u_idx, w)` and assemble Case 2 output!
    rcases hex_uw with ⟨u_idx, w, hw, _, hIndA⟩
    rcases hcond2 w hw with ⟨vstar, hvstar, eD₂, hIndB⟩
    let u := (eB₁ u_idx).1
    have hu_B1 : u ∈ B₁ := (eB₁ u_idx).2
    have hw_not1 : w ∉ B₁ := Finset.disjoint_right.mp h13 hw
    have hu_not3 : u ∉ B₃ := Finset.disjoint_left.mp h13 hu_B1
    have hwu : w ≠ u := fun h => hw_not1 (h ▸ hu_B1)
    let A := insert w (B₁.erase u)
    let B := B₃.erase w
    refine ⟨u, A, B, vstar, hvstar, eD₂, Finset.mem_union_left _ hu_B1, ?_, ?_, ?_, ?_, ?_, ?_, hIndA, hIndB⟩
    · simp only [A, Finset.mem_insert, Finset.mem_erase, not_or]; exact ⟨hwu.symm, fun h => h.1 rfl⟩
    · simp only [B, Finset.mem_erase, not_and]; intro _; exact hu_not3
    · rw [Finset.disjoint_left]
      intro v hvA hvB
      have hvB' := Finset.mem_erase.mp hvB
      rcases Finset.mem_insert.mp hvA with rfl | hv1
      · exact hvB'.1 rfl
      · exact Finset.disjoint_left.mp h13 (Finset.mem_erase.mp hv1).2 hvB'.2
    · ext v
      simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((rfl | ⟨hvu, hv1⟩) | ⟨hvw, hv3⟩)
        · exact ⟨hwu, Or.inr hw⟩
        · exact ⟨hvu, Or.inl hv1⟩
        · exact ⟨fun h => hu_not3 (h ▸ hv3), Or.inr hv3⟩
      · rintro ⟨hvu, hv1 | hv3⟩
        · exact Or.inl (Or.inr ⟨hvu, hv1⟩)
        · by_cases hvw : v = w
          · exact Or.inl (Or.inl hvw)
          · exact Or.inr ⟨hvw, hv3⟩
    · rw [Finset.card_insert_of_notMem (fun h => hw_not1 (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem hu_B1, hB₁]; omega
    · rw [Finset.card_erase_of_mem hw, hB₃]; omega

set_option maxHeartbeats 600000 in
/-- **Codim-4 → Codim-2 `w_{v₀} = t⁻¹ → ∞` Reduction (`codim4_to_codim2_inf_reduction`):**
Step 3 of Theorem 1.23!
On `|U| = d + 4` (`d ≥ 3`) with `v₀ : U`, `U' := {x : U // x ≠ v₀}` (`|U'| = d + 3`),
and `m` border columns `(E_col, sh_col)` (`sh_col c ≤ 1`):
specializing `w v₀ = t⁻¹`, `w x = C0 (w0 x)` and scaling `J₁ = {0..d-1} ↦ t⁻¹`, `J₂ = {d} ∪ Fin m ↦ 1`
converges to `codimBdyMat L_{U'} w0 (L_{·, v₀}) (d - 1) (m + 1) E_new sh_new`! -/
theorem codim4_to_codim2_inf_reduction {U K : Type} [Fintype U] [DecidableEq U] [Field K] [CharP K 2]
    (L : Tournament U) (bdy : U → ZMod 2) {d m : ℕ} (hd : 2 ≤ d)
    (v₀ : U) (hcardU' : Fintype.card {x : U // x ≠ v₀} = d + 3)
    (E_col : Fin m → U → ZMod 2) (sh_col : Fin m → ℕ)
    (hsh : ∀ c : Fin m, sh_col c ≤ 1)
    (w0 : {x : U // x ≠ v₀} → K) (hw0 : Function.Injective w0)
    (hR : (codimBdyMat (inducedTournament L (fun x => x ≠ v₀)) w0
      (fun x => L.adj x.1 v₀) (d - 1) (m + 1)
      (fun k x => Fin.lastCases (L.adj x.1 v₀ + bdy x.1) (fun c => E_col c x.1) k)
      (fun k => Fin.lastCases 0 sh_col k)).det ≠ 0) :
    ∃ w : U → RatFunc K, Function.Injective w ∧
      (codimBdyMat L w bdy d m E_col sh_col).det ≠ 0 := by
  let U' := {x : U // x ≠ v₀}
  let L_U' := inducedTournament L (fun x => x ≠ v₀)
  let t : RatFunc K := RatFunc.X
  have ht_ne : t ≠ 0 := RatFunc.X_ne_zero
  have hteC : ∀ b : ZMod 2, (C0 (tourEntry (K := K) b) : RatFunc K) = tourEntry (K := RatFunc K) b :=
    fun b => by rw [C0_val, tourEntry_map]
  have hC0_add : ∀ a b : K, C0 (a + b) = C0 a + C0 b := fun a b => Subtype.ext (by simp [C0_val, map_add])
  have hC0_mul : ∀ a b : K, C0 (a * b) = C0 a * C0 b := fun a b => Subtype.ext (by simp [C0_val, map_mul])
  have hC0_pow : ∀ (a : K) (n : ℕ), C0 (a ^ n) = C0 a ^ n := fun a n => Subtype.ext (by simp [C0_val, map_pow])
  -- Specialize `w v₀ = t⁻¹`, `w x = C0 (w0 x)`:
  let w : U → RatFunc K := fun v => if hv : v = v₀ then t⁻¹ else C0 (w0 ⟨v, hv⟩)
  have hw_v₀ : w v₀ = t⁻¹ := by simp [w]
  have hw_U' : ∀ x : U', w x.1 = (C0 (w0 x) : RatFunc K) := fun x => by simp [w, x.2]
  have hw_inj : Function.Injective w := by
    intro x y hxy
    have hnot : ∀ c : K, t⁻¹ ≠ (C0 c : RatFunc K) := fun c h => by
      have h1 : (C0 c * eps0 : Reg0 K) = 1 := by
        apply Subtype.ext; change (C0 c : RatFunc K) * t = 1
        rw [← h, inv_mul_cancel₀ ht_ne]
      have hev := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_C0, eval0_eps0, mul_zero] at hev
      exact zero_ne_one hev
    by_cases hx : x = v₀ <;> by_cases hy : y = v₀
    · rw [hx, hy]
    · rw [hx, hw_v₀, hw_U' ⟨y, hy⟩] at hxy; exact absurd hxy (hnot _)
    · rw [hy, hw_v₀, hw_U' ⟨x, hx⟩] at hxy; exact absurd hxy.symm (hnot _)
    · rw [hw_U' ⟨x, hx⟩, hw_U' ⟨y, hy⟩] at hxy
      have hev := congrArg eval0 (Subtype.ext hxy : (C0 (w0 ⟨x, hx⟩) : Reg0 K) = C0 (w0 ⟨y, hy⟩))
      simp only [eval0_C0] at hev; exact congrArg Subtype.val (hw0 hev)
  refine ⟨w, hw_inj, ?_⟩
  let f : U' → Reg0 K := fun x => 1 + eps0 * C0 (w0 x)
  have hf_ev : ∀ x : U', eval0 (f x) = 1 := fun x => by simp [f]
  have hf_ne : ∀ x : U', eval0 (f x) ≠ 0 := fun x => by rw [hf_ev]; exact one_ne_zero
  have hx_v₀ : ∀ x : U', w x.1 + w v₀ = (f x : RatFunc K) * t⁻¹ := fun x => by
    rw [hw_U' x, hw_v₀]
    simp only [f, Subring.coe_add, OneMemClass.coe_one, Subring.coe_mul, eps0_val]
    have hmul : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_ne
    calc
      (C0 (w0 x) : RatFunc K) + t⁻¹ = t⁻¹ + (t * t⁻¹) * C0 (w0 x) := by rw [hmul]; ring
      _ = _ := by ring
  let lagU' : U' → Reg0 K := fun x => C0 (lagWt w0 x) * invReg0 (f x) (hf_ne x)
  let lagV₀ : Reg0 K := ∏ y : U', invReg0 (f y) (hf_ne y)
  have hlagU'_ev : ∀ x : U', eval0 (lagU' x) = lagWt w0 x := fun x => by simp [lagU', hf_ev]
  have hlagV₀_ev : eval0 lagV₀ = 1 := by simp [lagV₀, hf_ev]
  have hlag_U' : ∀ x : U', lagWt w x.1 = t * (lagU' x : RatFunc K) := fun x => by
    unfold lagWt
    have hv_mem : v₀ ∈ (Finset.univ : Finset U).erase x.1 := Finset.mem_erase.mpr ⟨x.2.symm, Finset.mem_univ v₀⟩
    rw [← Finset.mul_prod_erase _ _ hv_mem]
    have hrest : (∏ y ∈ ((Finset.univ : Finset U).erase x.1).erase v₀, (w x.1 - w y)) =
        (C0 (∏ y ∈ (Finset.univ : Finset U').erase x, (w0 x - w0 y)) : RatFunc K) := by
      rw [C0_val, map_prod]
      refine Finset.prod_bij (fun y hy => ⟨y, (Finset.mem_erase.mp hy).1⟩)
        (fun y hy => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y hy => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
        (fun y hy => by
          have hyv : y ≠ v₀ := (Finset.mem_erase.mp hy).1
          rw [hw_U' x, hw_U' ⟨y, hyv⟩, C0_val, C0_val, ← map_sub])
    rw [hrest, char2_sub_eq_add (w x.1) (w v₀), hx_v₀ x]
    simp only [lagU', lagWt, Subring.coe_mul, invReg0_val, C0_val, map_inv₀]
    rw [mul_inv, mul_inv, inv_inv]; ring
  have hlag_v₀ : lagWt w v₀ = t ^ (d + 3) * (lagV₀ : RatFunc K) := by
    unfold lagWt
    have hrest : (∏ y ∈ (Finset.univ : Finset U).erase v₀, (w v₀ - w y)) =
        ∏ y : U', ((f y : RatFunc K) * t⁻¹) := by
      symm
      refine Finset.prod_bij (fun y _ => y.1)
        (fun y _ => Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
        (fun y _ => by rw [char2_sub_eq_add, add_comm, hx_v₀ y])
    rw [hrest, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardU', inv_pow]
    simp only [lagV₀, SubmonoidClass.coe_finsetProd, invReg0_val]
    rw [mul_inv, inv_inv, Finset.prod_inv_distrib]; ring
  -- Diagonal scaling `S`: `inl a` (`a < d`) ↦ `t⁻¹`, `inl d` ↦ `1`, `inr c` ↦ `1`:
  let Q := codimBdyMat L w bdy d m E_col sh_col
  let sc : Fin (d + 1) ⊕ Fin m → RatFunc K := fun
    | Sum.inl a => if a.1 < d then t⁻¹ else 1
    | Sum.inr _ => 1
  let S : Matrix (Fin (d + 1) ⊕ Fin m) (Fin (d + 1) ⊕ Fin m) (RatFunc K) := Matrix.diagonal sc
  have hSQS : ∀ i j, (S * Q * S) i j = sc i * sc j * Q i j := fun i j => by
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  -- Target `eval0` limit matrix:
  let L_lim : Matrix (Fin (d + 1) ⊕ Fin m) (Fin (d + 1) ⊕ Fin m) K :=
    Matrix.of fun i j =>
      match i, j with
      | Sum.inl a, Sum.inl b =>
          if a.1 < d ∧ b.1 < d then
            (∑ x : U', ∑ y : U', tourEntry (K := K) (L_U'.adj x y) * lagWt w0 x * lagWt w0 y *
              (w0 x + w0 y) ^ 3 * w0 x ^ a.1 * w0 y ^ b.1) +
            (if b.1 = d - 1 then ∑ x : U', tourEntry (K := K) (L.adj x.1 v₀) * lagWt w0 x * w0 x ^ a.1 else 0) +
            (if a.1 = d - 1 then ∑ y : U', tourEntry (K := K) (L.adj y.1 v₀) * lagWt w0 y * w0 y ^ b.1 else 0)
          else if a.1 < d ∧ b.1 = d then
            ∑ x : U', tourEntry (K := K) (L.adj x.1 v₀ + bdy x.1) * lagWt w0 x * w0 x ^ a.1
          else if a.1 = d ∧ b.1 < d then
            ∑ y : U', tourEntry (K := K) (L.adj y.1 v₀ + bdy y.1) * lagWt w0 y * w0 y ^ b.1
          else 0
      | Sum.inl r, Sum.inr c =>
          if r.1 < d then
            ∑ x : U', tourEntry (K := K) (E_col c x.1) * lagWt w0 x * w0 x ^ (r.1 + sh_col c)
          else 0
      | Sum.inr c, Sum.inl r =>
          if r.1 < d then
            ∑ x : U', tourEntry (K := K) (E_col c x.1) * lagWt w0 x * w0 x ^ (r.1 + sh_col c)
          else 0
      | Sum.inr _, Sum.inr _ => 0
  -- 1. Border block `genBorderColMat`:
  have hbdr_reg : ∀ (r : Fin (d + 1)) (c : Fin m),
      ∃ z : Reg0 K, eval0 z = L_lim (Sum.inl r) (Sum.inr c) ∧
        (z : RatFunc K) = sc (Sum.inl r) * sc (Sum.inr c) * genBorderColMat w d m E_col sh_col r c := by
    intro r c
    have hshc : sh_col c ≤ 1 := hsh c
    unfold genBorderColMat; simp only [Matrix.of_apply]
    rw [sum_split_a v₀]
    by_cases hr : r.1 < d
    · have hsc : sc (Sum.inl r) * sc (Sum.inr c) = t⁻¹ := by simp [sc, hr]
      rw [hsc, mul_add]
      let ex0 := d + 3 - (r.1 + sh_col c) - 1
      have hex0 : 1 ≤ ex0 := by omega
      let reg0 : Reg0 K := eps0 ^ ex0 * C0 (tourEntry (K := K) (E_col c v₀)) * lagV₀
      have hreg0 : (reg0 : RatFunc K) = t⁻¹ * (tourEntry (K := RatFunc K) (E_col c v₀) * lagWt w v₀ * w v₀ ^ (r.1 + sh_col c)) := by
        rw [hlag_v₀, hw_v₀, inv_pow]
        simp only [reg0, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
        have hpow : t⁻¹ * t ^ (d + 3) * (t ^ (r.1 + sh_col c))⁻¹ = t ^ ex0 := by
          have hinv : t⁻¹ * (t ^ (r.1 + sh_col c))⁻¹ = (t ^ (1 + (r.1 + sh_col c)))⁻¹ := by
            rw [← mul_inv, add_comm 1, pow_succ, mul_comm]
          calc
            t⁻¹ * t ^ (d + 3) * (t ^ (r.1 + sh_col c))⁻¹ = t ^ (d + 3) * (t⁻¹ * (t ^ (r.1 + sh_col c))⁻¹) := by ring
            _ = t ^ (d + 3) * (t ^ (1 + (r.1 + sh_col c)))⁻¹ := by rw [hinv]
            _ = t ^ (d + 3 - (1 + (r.1 + sh_col c))) := ratFuncX_pow_mul_inv (by omega)
            _ = t ^ ex0 := by congr 1; omega
        calc
          t ^ ex0 * tourEntry (K := RatFunc K) (E_col c v₀) * (lagV₀ : RatFunc K)
            = (t⁻¹ * t ^ (d + 3) * (t ^ (r.1 + sh_col c))⁻¹) * (tourEntry (K := RatFunc K) (E_col c v₀) * lagV₀) := by rw [hpow]; ring
          _ = _ := by ring
      let regX : U' → Reg0 K := fun x => C0 (tourEntry (K := K) (E_col c x.1)) * lagU' x * C0 (w0 x) ^ (r.1 + sh_col c)
      refine ⟨reg0 + ∑ x : U', regX x, ?_, ?_⟩
      · simp only [map_add, map_sum, reg0, regX, map_mul, map_pow, eval0_eps0, zero_pow (by omega : ex0 ≠ 0),
          zero_mul, zero_add, eval0_C0, hlagU'_ev, L_lim, Matrix.of_apply, if_pos hr]
      · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, hreg0, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hlag_U' x, hw_U' x]; simp only [regX, Subring.coe_mul, SubmonoidClass.coe_pow, hteC]
        calc
          _ = (t⁻¹ * t) * (tourEntry (K := RatFunc K) (E_col c x.1) * (lagU' x : RatFunc K) * (C0 (w0 x)) ^ (r.1 + sh_col c)) := by
            rw [inv_mul_cancel₀ ht_ne, one_mul]
          _ = _ := by ring
    · have hsc : sc (Sum.inl r) * sc (Sum.inr c) = 1 := by simp [sc, hr]
      rw [hsc, one_mul]
      have hrd : r.1 = d := by have := r.2; omega
      let ex0 := d + 3 - (r.1 + sh_col c)
      have hex0 : 1 ≤ ex0 := by omega
      let reg0 : Reg0 K := eps0 ^ ex0 * C0 (tourEntry (K := K) (E_col c v₀)) * lagV₀
      let regX : U' → Reg0 K := fun x => eps0 * C0 (tourEntry (K := K) (E_col c x.1)) * lagU' x * C0 (w0 x) ^ (r.1 + sh_col c)
      refine ⟨reg0 + ∑ x : U', regX x, ?_, ?_⟩
      · simp only [map_add, map_sum, reg0, regX, map_mul, map_pow, eval0_eps0,
          zero_pow (by omega : ex0 ≠ 0), zero_mul, zero_add, Finset.sum_const_zero, L_lim, Matrix.of_apply, if_neg hr]
      · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum]
        congr 1
        · rw [hlag_v₀, hw_v₀, inv_pow]; simp only [reg0, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
          have hpow : t ^ (d + 3) * (t ^ (r.1 + sh_col c))⁻¹ = t ^ ex0 := ratFuncX_pow_mul_inv (by omega)
          calc
            t ^ ex0 * tourEntry (K := RatFunc K) (E_col c v₀) * (lagV₀ : RatFunc K)
              = (t ^ (d + 3) * (t ^ (r.1 + sh_col c))⁻¹) * (tourEntry (K := RatFunc K) (E_col c v₀) * lagV₀) := by rw [hpow]; ring
            _ = _ := by ring
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [hlag_U' x, hw_U' x]; simp only [regX, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]; ring
  -- 2. Box block `bdyBoxMat`:
  have hbox_reg : ∀ (a b : Fin (d + 1)),
      ∃ z : Reg0 K, eval0 z = L_lim (Sum.inl a) (Sum.inl b) ∧
        (z : RatFunc K) = sc (Sum.inl a) * sc (Sum.inl b) * bdyBoxMat L w bdy d a b := by
    intro a b
    let ea := if a.1 < d then 1 else 0
    let eb := if b.1 < d then 1 else 0
    let e := ea + eb
    have hsc_e : sc (Sum.inl a) * sc (Sum.inl b) = (t ^ e)⁻¹ := by
      have hsa : sc (Sum.inl a) = (t ^ ea)⁻¹ := by by_cases ha : a.1 < d <;> simp [sc, ea, ha]
      have hsb : sc (Sum.inl b) = (t ^ eb)⁻¹ := by by_cases hb : b.1 < d <;> simp [sc, eb, hb]
      rw [hsa, hsb, ← mul_inv, ← pow_add]
    rw [hsc_e]
    unfold bdyBoxMat; simp only [Matrix.of_apply]
    let T : U → U → RatFunc K := fun x y =>
      tourEntry (K := RatFunc K) (L.adj x y) * lagWt w x * lagWt w y * (w x + w y) ^ 3 * w x ^ a.1 * w y ^ b.1
    have hT00 : T v₀ v₀ = 0 := by simp [T, L.irrefl, tourEntry_zero]
    have hsum_T : (∑ x : U, ∑ y : U, T x y) =
        (∑ x : U', ∑ y : U', T x.1 y.1) + (∑ x : U', T x.1 v₀) + (∑ y : U', T v₀ y.1) := by
      rw [sum_split_a v₀ (fun x => ∑ y : U, T x y), sum_split_a v₀ (fun y => T v₀ y), hT00, zero_add]
      have hU' : (∑ x : U', ∑ y : U, T x.1 y) = (∑ x : U', T x.1 v₀) + ∑ x : U', ∑ y : U', T x.1 y.1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => sum_split_a v₀ (fun y => T x.1 y)
      rw [hU']; ring
    have he_le2 : e ≤ 2 := by simp only [e, ea, eb]; split_ifs <;> omega
    -- Part 1: `(U', U')`: `t^(2 - e)` (`= 0` iff `a < d ∧ b < d`!)
    let regUU : U' → U' → Reg0 K := fun x y =>
      eps0 ^ (2 - e) * C0 (tourEntry (K := K) (L.adj x.1 y.1) * (w0 x + w0 y) ^ 3 * w0 x ^ a.1 * w0 y ^ b.1) *
        lagU' x * lagU' y
    have hregUU : ∀ x y : U', (regUU x y : RatFunc K) = (t ^ e)⁻¹ * T x.1 y.1 := fun x y => by
      dsimp only [T]; rw [hlag_U' x, hlag_U' y, hw_U' x, hw_U' y]
      simp only [regUU, hC0_mul, hC0_pow, hC0_add, Subring.coe_mul, Subring.coe_add,
        SubmonoidClass.coe_pow, eps0_val, hteC]
      have hpow : (t ^ e)⁻¹ * t * t = t ^ (2 - e) := by
        calc (t ^ e)⁻¹ * t * t = t ^ 2 * (t ^ e)⁻¹ := by ring
          _ = t ^ (2 - e) := ratFuncX_pow_mul_inv he_le2
      calc
        t ^ (2 - e) * (tourEntry (K := RatFunc K) (L.adj x.1 y.1) * ((C0 (w0 x) : RatFunc K) + C0 (w0 y)) ^ 3 *
            (C0 (w0 x)) ^ a.1 * (C0 (w0 y)) ^ b.1) * lagU' x * lagU' y
          = ((t ^ e)⁻¹ * t * t) * (tourEntry (K := RatFunc K) (L.adj x.1 y.1) *
              ((C0 (w0 x) : RatFunc K) + C0 (w0 y)) ^ 3 * (C0 (w0 x)) ^ a.1 * (C0 (w0 y)) ^ b.1 *
              lagU' x * lagU' y) := by rw [hpow]; ring
        _ = _ := by ring
    -- Part 2: `(x, v₀)`: `t^(d + 1 - b - e)` (`= 0` iff `(a < d ∧ b = d - 1) ∨ (a < d ∧ b = d)`)!
    let exXv := d + 1 - b.1 - e
    have hexXv_ge : e ≤ d + 1 - b.1 := by have := b.2; simp only [e, ea, eb]; split_ifs <;> omega
    let regXv : U' → Reg0 K := fun x =>
      eps0 ^ exXv * C0 (tourEntry (K := K) (L.adj x.1 v₀)) * lagU' x * lagV₀ * f x ^ 3 * C0 (w0 x) ^ a.1
    have hregXv : ∀ x : U', (regXv x : RatFunc K) = (t ^ e)⁻¹ * T x.1 v₀ := fun x => by
      dsimp only [T]; rw [hlag_U' x, hlag_v₀, hx_v₀ x, hw_U' x, hw_v₀, mul_pow, inv_pow]
      simp only [regXv, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
      have hb_le : b.1 ≤ d := by have := b.2; omega
      have hpow : (t ^ e)⁻¹ * t * t ^ (d + 3) * (t ^ 3)⁻¹ * (t ^ b.1)⁻¹ = t ^ exXv := by
        have hinv : (t ^ e)⁻¹ * (t ^ 3)⁻¹ * (t ^ b.1)⁻¹ = (t ^ (e + 3 + b.1))⁻¹ := by
          rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
        calc
          (t ^ e)⁻¹ * t * t ^ (d + 3) * (t ^ 3)⁻¹ * (t ^ b.1)⁻¹
            = t ^ (1 + (d + 3)) * ((t ^ e)⁻¹ * (t ^ 3)⁻¹ * (t ^ b.1)⁻¹) := by rw [pow_add t 1 (d + 3), pow_one]; ring
          _ = t ^ (1 + (d + 3)) * (t ^ (e + 3 + b.1))⁻¹ := by rw [hinv]
          _ = t ^ (1 + (d + 3) - (e + 3 + b.1)) := ratFuncX_pow_mul_inv (by omega)
          _ = t ^ exXv := by congr 1; omega
      calc
        t ^ exXv * tourEntry (K := RatFunc K) (L.adj x.1 v₀) * (lagU' x : RatFunc K) * lagV₀ * (f x) ^ 3 * (C0 (w0 x)) ^ a.1
          = ((t ^ e)⁻¹ * t * t ^ (d + 3) * (t ^ 3)⁻¹ * (t ^ b.1)⁻¹) *
              (tourEntry (K := RatFunc K) (L.adj x.1 v₀) * (lagU' x : RatFunc K) * lagV₀ * (f x) ^ 3 * (C0 (w0 x)) ^ a.1) := by
            rw [hpow]; ring
        _ = _ := by ring
    -- Part 3: `(v₀, y)`: `t^(d + 1 - a - e)` (`= 0` iff `(a = d - 1 ∧ b < d) ∨ (a = d ∧ b < d)`)!
    let exVy := d + 1 - a.1 - e
    have hexVy_ge : e ≤ d + 1 - a.1 := by have := a.2; simp only [e, ea, eb]; split_ifs <;> omega
    let regVy : U' → Reg0 K := fun y =>
      eps0 ^ exVy * C0 (tourEntry (K := K) (L.adj v₀ y.1)) * lagV₀ * lagU' y * f y ^ 3 * C0 (w0 y) ^ b.1
    have hregVy : ∀ y : U', (regVy y : RatFunc K) = (t ^ e)⁻¹ * T v₀ y.1 := fun y => by
      dsimp only [T]; rw [hlag_U' y, hlag_v₀, add_comm (w v₀) (w y.1), hx_v₀ y, hw_U' y, hw_v₀, mul_pow, inv_pow]
      simp only [regVy, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
      have ha_le : a.1 ≤ d := by have := a.2; omega
      have hpow : (t ^ e)⁻¹ * t ^ (d + 3) * t * (t ^ 3)⁻¹ * (t ^ a.1)⁻¹ = t ^ exVy := by
        have hinv : (t ^ e)⁻¹ * (t ^ 3)⁻¹ * (t ^ a.1)⁻¹ = (t ^ (e + 3 + a.1))⁻¹ := by
          rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
        calc
          (t ^ e)⁻¹ * t ^ (d + 3) * t * (t ^ 3)⁻¹ * (t ^ a.1)⁻¹
            = t ^ ((d + 3) + 1) * ((t ^ e)⁻¹ * (t ^ 3)⁻¹ * (t ^ a.1)⁻¹) := by rw [pow_add t (d + 3) 1, pow_one]; ring
          _ = t ^ ((d + 3) + 1) * (t ^ (e + 3 + a.1))⁻¹ := by rw [hinv]
          _ = t ^ ((d + 3) + 1 - (e + 3 + a.1)) := ratFuncX_pow_mul_inv (by omega)
          _ = t ^ exVy := by congr 1; omega
      calc
        t ^ exVy * tourEntry (K := RatFunc K) (L.adj v₀ y.1) * (lagV₀ : RatFunc K) * lagU' y * (f y) ^ 3 * (C0 (w0 y)) ^ b.1
          = ((t ^ e)⁻¹ * t ^ (d + 3) * t * (t ^ 3)⁻¹ * (t ^ a.1)⁻¹) *
              (tourEntry (K := RatFunc K) (L.adj v₀ y.1) * (lagV₀ : RatFunc K) * lagU' y * (f y) ^ 3 * (C0 (w0 y)) ^ b.1) := by
            rw [hpow]; ring
        _ = _ := by ring
    -- Part 4: Boundary terms (`b = d` and `a = d`):
    have hbdy_reg : ∃ rB : Reg0 K,
        eval0 rB = (if a.1 < d ∧ b.1 = d then ∑ x : U', tourEntry (K := K) (bdy x.1) * lagWt w0 x * w0 x ^ a.1
          else if a.1 = d ∧ b.1 < d then ∑ y : U', tourEntry (K := K) (bdy y.1) * lagWt w0 y * w0 y ^ b.1 else 0) ∧
        (rB : RatFunc K) = (t ^ e)⁻¹ *
          ((if b.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ a.1 else 0) +
           (if a.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ b.1 else 0)) := by
      by_cases h1 : a.1 < d ∧ b.1 = d
      · have hane : a.1 ≠ d := by omega
        have he1 : e = 1 := by simp [e, ea, eb, h1.1, h1.2]
        rw [if_pos h1.2, if_neg hane, add_zero, he1, pow_one, sum_split_a v₀]
        let ex0 := d + 3 - a.1 - 1
        have hex0 : 1 ≤ ex0 := by omega
        let r0 : Reg0 K := eps0 ^ ex0 * C0 (tourEntry (K := K) (bdy v₀)) * lagV₀
        let rX : U' → Reg0 K := fun x => C0 (tourEntry (K := K) (bdy x.1)) * lagU' x * C0 (w0 x) ^ a.1
        refine ⟨r0 + ∑ x : U', rX x, ?_, ?_⟩
        · simp only [map_add, map_sum, r0, rX, map_mul, map_pow, eval0_eps0,
            zero_pow (by omega : ex0 ≠ 0), zero_mul, zero_add, eval0_C0, hlagU'_ev, if_pos h1]
        · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, mul_add, Finset.mul_sum]
          congr 1
          · rw [hlag_v₀, hw_v₀, inv_pow]; simp only [r0, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
            have hpow : t⁻¹ * t ^ (d + 3) * (t ^ a.1)⁻¹ = t ^ ex0 := by
              have hinv : t⁻¹ * (t ^ a.1)⁻¹ = (t ^ (1 + a.1))⁻¹ := by rw [← mul_inv, add_comm 1, pow_succ, mul_comm]
              calc t⁻¹ * t ^ (d + 3) * (t ^ a.1)⁻¹ = t ^ (d + 3) * (t⁻¹ * (t ^ a.1)⁻¹) := by ring
                _ = t ^ (d + 3) * (t ^ (1 + a.1))⁻¹ := by rw [hinv]
                _ = t ^ (d + 3 - (1 + a.1)) := ratFuncX_pow_mul_inv (by omega)
                _ = t ^ ex0 := by congr 1; omega
            calc t ^ ex0 * tourEntry (K := RatFunc K) (bdy v₀) * (lagV₀ : RatFunc K)
                = (t⁻¹ * t ^ (d + 3) * (t ^ a.1)⁻¹) * (tourEntry (K := RatFunc K) (bdy v₀) * lagV₀) := by rw [hpow]; ring
              _ = _ := by ring
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [hlag_U' x, hw_U' x]; simp only [rX, Subring.coe_mul, SubmonoidClass.coe_pow, hteC]
            calc _ = (t⁻¹ * t) * (tourEntry (K := RatFunc K) (bdy x.1) * (lagU' x : RatFunc K) * (C0 (w0 x)) ^ a.1) := by
                  rw [inv_mul_cancel₀ ht_ne, one_mul]
              _ = _ := by ring
      · by_cases h2 : a.1 = d ∧ b.1 < d
        · have hbne : b.1 ≠ d := by omega
          have he1 : e = 1 := by simp [e, ea, eb, h2.1, h2.2]
          rw [if_neg hbne, if_pos h2.1, zero_add, he1, pow_one, sum_split_a v₀]
          let ex0 := d + 3 - b.1 - 1
          have hex0 : 1 ≤ ex0 := by omega
          let r0 : Reg0 K := eps0 ^ ex0 * C0 (tourEntry (K := K) (bdy v₀)) * lagV₀
          let rY : U' → Reg0 K := fun y => C0 (tourEntry (K := K) (bdy y.1)) * lagU' y * C0 (w0 y) ^ b.1
          refine ⟨r0 + ∑ y : U', rY y, ?_, ?_⟩
          · simp only [map_add, map_sum, r0, rY, map_mul, map_pow, eval0_eps0,
              zero_pow (by omega : ex0 ≠ 0), zero_mul, zero_add, eval0_C0, hlagU'_ev, if_neg h1, if_pos h2]
          · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, mul_add, Finset.mul_sum]
            congr 1
            · rw [hlag_v₀, hw_v₀, inv_pow]; simp only [r0, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hteC]
              have hpow : t⁻¹ * t ^ (d + 3) * (t ^ b.1)⁻¹ = t ^ ex0 := by
                have hinv : t⁻¹ * (t ^ b.1)⁻¹ = (t ^ (1 + b.1))⁻¹ := by rw [← mul_inv, add_comm 1, pow_succ, mul_comm]
                calc t⁻¹ * t ^ (d + 3) * (t ^ b.1)⁻¹ = t ^ (d + 3) * (t⁻¹ * (t ^ b.1)⁻¹) := by ring
                  _ = t ^ (d + 3) * (t ^ (1 + b.1))⁻¹ := by rw [hinv]
                  _ = t ^ (d + 3 - (1 + b.1)) := ratFuncX_pow_mul_inv (by omega)
                  _ = t ^ ex0 := by congr 1; omega
              calc t ^ ex0 * tourEntry (K := RatFunc K) (bdy v₀) * (lagV₀ : RatFunc K)
                  = (t⁻¹ * t ^ (d + 3) * (t ^ b.1)⁻¹) * (tourEntry (K := RatFunc K) (bdy v₀) * lagV₀) := by rw [hpow]; ring
                _ = _ := by ring
            · refine Finset.sum_congr rfl fun y _ => ?_
              rw [hlag_U' y, hw_U' y]; simp only [rY, Subring.coe_mul, SubmonoidClass.coe_pow, hteC]
              calc _ = (t⁻¹ * t) * (tourEntry (K := RatFunc K) (bdy y.1) * (lagU' y : RatFunc K) * (C0 (w0 y)) ^ b.1) := by
                    rw [inv_mul_cancel₀ ht_ne, one_mul]
                _ = _ := by ring
        · refine ⟨0, by simp [h1, h2], ?_⟩
          have ha_le : a.1 ≤ d := by have := a.2; omega
          have hb_le : b.1 ≤ d := by have := b.2; omega
          by_cases ha : a.1 = d
          · have hb : b.1 = d := by omega
            simp only [ha, hb, ↓reduceIte, char2_add_self, mul_zero, ZeroMemClass.coe_zero]
          · have hb : b.1 ≠ d := by omega
            simp only [if_neg ha, if_neg hb, add_zero, mul_zero, ZeroMemClass.coe_zero]
    rcases hbdy_reg with ⟨rB, hrB_ev, hrB_val⟩
    refine ⟨(∑ x : U', ∑ y : U', regUU x y) + (∑ x : U', regXv x) + (∑ y : U', regVy y) + rB, ?_, ?_⟩
    · have hev_UU : eval0 (∑ x : U', ∑ y : U', regUU x y) =
          if a.1 < d ∧ b.1 < d then
            ∑ x : U', ∑ y : U', tourEntry (K := K) (L_U'.adj x y) * lagWt w0 x * lagWt w0 y *
              (w0 x + w0 y) ^ 3 * w0 x ^ a.1 * w0 y ^ b.1 else 0 := by
        by_cases h0 : a.1 < d ∧ b.1 < d
        · have he2 : 2 - e = 0 := by simp [e, ea, eb, h0.1, h0.2]
          simp only [map_sum, regUU, he2, pow_zero, one_mul, map_mul, eval0_C0, hlagU'_ev,
            if_pos h0, L_U', inducedTournament]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        · have he_pos : 2 - e ≠ 0 := by simp only [e, ea, eb]; split_ifs <;> omega
          simp only [map_sum, regUU, map_mul, map_pow, eval0_eps0, zero_pow he_pos, zero_mul,
            Finset.sum_const_zero, if_neg h0]
      have hev_Xv : eval0 (∑ x : U', regXv x) =
          if (a.1 < d ∧ b.1 = d - 1) ∨ (a.1 < d ∧ b.1 = d) then
            ∑ x : U', tourEntry (K := K) (L.adj x.1 v₀) * lagWt w0 x * w0 x ^ a.1 else 0 := by
        by_cases h : (a.1 < d ∧ b.1 = d - 1) ∨ (a.1 < d ∧ b.1 = d)
        · have hex0 : exXv = 0 := by
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (simp only [exXv, e, ea, eb, ha, ↓reduceIte]; split_ifs <;> omega)
          simp only [map_sum, regXv, hex0, pow_zero, one_mul, map_mul, map_pow, eval0_C0,
            hlagU'_ev, hlagV₀_ev, hf_ev, one_pow, mul_one, if_pos h]
        · have hex_pos : exXv ≠ 0 := by have := a.2; have := b.2; simp only [exXv, e, ea, eb]; split_ifs <;> omega
          simp only [map_sum, regXv, map_mul, map_pow, eval0_eps0, zero_pow hex_pos, zero_mul,
            Finset.sum_const_zero, if_neg h]
      have hev_Vy : eval0 (∑ y : U', regVy y) =
          if (a.1 = d - 1 ∧ b.1 < d) ∨ (a.1 = d ∧ b.1 < d) then
            ∑ y : U', tourEntry (K := K) (L.adj y.1 v₀) * lagWt w0 y * w0 y ^ b.1 else 0 := by
        by_cases h : (a.1 = d - 1 ∧ b.1 < d) ∨ (a.1 = d ∧ b.1 < d)
        · have hex0 : exVy = 0 := by
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (simp only [exVy, e, ea, eb, hb, ↓reduceIte]; split_ifs <;> omega)
          have hb_lt : b.1 + 1 < Fintype.card {x : U // x ≠ v₀} := by
            rw [hcardU']; rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega
          simp only [map_sum, regVy, hex0, pow_zero, one_mul, map_mul, map_pow, eval0_C0,
            hlagU'_ev, hlagV₀_ev, hf_ev, one_pow, mul_one, if_pos h]
          exact sum_tour_flip_eq L v₀ hw0 hb_lt
        · have hex_pos : exVy ≠ 0 := by have := a.2; have := b.2; simp only [exVy, e, ea, eb]; split_ifs <;> omega
          simp only [map_sum, regVy, map_mul, map_pow, eval0_eps0, zero_pow hex_pos, zero_mul,
            Finset.sum_const_zero, if_neg h]
      simp only [map_add, hev_UU, hev_Xv, hev_Vy, hrB_ev, L_lim, Matrix.of_apply]
      by_cases h0 : a.1 < d ∧ b.1 < d
      · have h1 : ¬ (a.1 < d ∧ b.1 = d) := by omega
        have h2 : ¬ (a.1 = d ∧ b.1 < d) := by omega
        have hx_iff : ((a.1 < d ∧ b.1 = d - 1) ∨ (a.1 < d ∧ b.1 = d)) ↔ b.1 = d - 1 := by omega
        have hy_iff : ((a.1 = d - 1 ∧ b.1 < d) ∨ (a.1 = d ∧ b.1 < d)) ↔ a.1 = d - 1 := by omega
        simp only [if_pos h0, if_neg h1, if_neg h2, hx_iff, hy_iff, add_zero]
      · by_cases h1 : a.1 < d ∧ b.1 = d
        · have h2 : ¬ (a.1 = d ∧ b.1 < d) := by omega
          have hx_t : (a.1 < d ∧ b.1 = d - 1) ∨ (a.1 < d ∧ b.1 = d) := Or.inr h1
          have hy_f : ¬ ((a.1 = d - 1 ∧ b.1 < d) ∨ (a.1 = d ∧ b.1 < d)) := by omega
          simp only [if_neg h0, if_pos h1, if_neg h2, if_pos hx_t, if_neg hy_f, zero_add, add_zero, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by rw [tourEntry_add]; ring
        · by_cases h2 : a.1 = d ∧ b.1 < d
          · have hx_f : ¬ ((a.1 < d ∧ b.1 = d - 1) ∨ (a.1 < d ∧ b.1 = d)) := by omega
            have hy_t : (a.1 = d - 1 ∧ b.1 < d) ∨ (a.1 = d ∧ b.1 < d) := Or.inr h2
            simp only [if_neg h0, if_neg h1, if_pos h2, if_neg hx_f, if_pos hy_t, zero_add, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by rw [tourEntry_add]; ring
          · have hx_f : ¬ ((a.1 < d ∧ b.1 = d - 1) ∨ (a.1 < d ∧ b.1 = d)) := by omega
            have hy_f : ¬ ((a.1 = d - 1 ∧ b.1 < d) ∨ (a.1 = d ∧ b.1 < d)) := by omega
            simp only [if_neg h0, if_neg h1, if_neg h2, if_neg hx_f, if_neg hy_f, add_zero]
    · simp only [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, hregUU, hregXv, hregVy, hrB_val]
      have hrhs : (t ^ e)⁻¹ * ((∑ x : U, ∑ y : U, T x y) +
            (if b.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ a.1 else 0) +
            (if a.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ b.1 else 0)) =
          (t ^ e)⁻¹ * (∑ x : U', ∑ y : U', T x.1 y.1) + (t ^ e)⁻¹ * (∑ x : U', T x.1 v₀) +
          (t ^ e)⁻¹ * (∑ y : U', T v₀ y.1) +
          (t ^ e)⁻¹ * ((if b.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ a.1 else 0) +
            (if a.1 = d then ∑ x : U, tourEntry (K := RatFunc K) (bdy x) * lagWt w x * w x ^ b.1 else 0)) := by
        rw [hsum_T]; ring
      change _ = (t ^ e)⁻¹ * ((∑ x : U, ∑ y : U, T x y) + _ + _)
      rw [hrhs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1; congr 1; congr 1
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  -- Assemble `A` and reindex `L_lim` to match `codimBdyMat L_U' w0 (L_{·, v₀}) (d - 1) (m + 1) ...`!
  let A : Matrix (Fin (d + 1) ⊕ Fin m) (Fin (d + 1) ⊕ Fin m) (Reg0 K) :=
    Matrix.of fun i j =>
      match i, j with
      | Sum.inl a, Sum.inl b => (hbox_reg a b).choose
      | Sum.inl r, Sum.inr c => (hbdr_reg r c).choose
      | Sum.inr c, Sum.inl r => (hbdr_reg r c).choose
      | Sum.inr _, Sum.inr _ => 0
  have hscaled : S * Q * S = A.map (Reg0 K).subtype := by
    ext i j; rw [hSQS]
    cases i with
    | inl a =>
      cases j with
      | inl b => exact (hbox_reg a b).choose_spec.2.symm
      | inr c => exact (hbdr_reg a c).choose_spec.2.symm
    | inr c =>
      cases j with
      | inl r =>
        have hsym : sc (Sum.inr c) * sc (Sum.inl r) * Q (Sum.inr c) (Sum.inl r) =
            sc (Sum.inl r) * sc (Sum.inr c) * genBorderColMat w d m E_col sh_col r c := by
          simp only [Q, codimBdyMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]; ring
        rw [hsym]; exact (hbdr_reg r c).choose_spec.2.symm
      | inr c' => simp [Q, codimBdyMat, A]
  refine det_ne_zero_of_scaled_reg0 Q S S A hscaled ?_
  have hevA : A.map eval0 = L_lim := by
    ext i j
    cases i with
    | inl a =>
      cases j with
      | inl b => exact (hbox_reg a b).choose_spec.1
      | inr c => exact (hbdr_reg a c).choose_spec.1
    | inr c =>
      cases j with
      | inl r => exact (hbdr_reg r c).choose_spec.1
      | inr c' => simp [A, L_lim]
  rw [hevA]
  let eIdx : (Fin (d - 1 + 1) ⊕ Fin (m + 1)) ≃ (Fin (d + 1) ⊕ Fin m) :=
    { toFun := fun
        | Sum.inl r => Sum.inl ⟨r.1, by omega⟩
        | Sum.inr k => Fin.lastCases (Sum.inl (Fin.last d)) (fun c => Sum.inr c) k
      invFun := fun
        | Sum.inl a => Fin.lastCases (Sum.inr (Fin.last m)) (fun r => Sum.inl ⟨r.1, by omega⟩) a
        | Sum.inr c => Sum.inr c.castSucc
      left_inv := fun
        | Sum.inl r => by
            dsimp only
            have hlt : (⟨r.1, by omega⟩ : Fin (d + 1)) = (⟨r.1, by omega⟩ : Fin d).castSucc := rfl
            rw [hlt, Fin.lastCases_castSucc]
        | Sum.inr k => Fin.lastCases (by simp) (fun c => by simp) k
      right_inv := fun
        | Sum.inl a => Fin.lastCases (by simp) (fun r => by simp; rfl) a
        | Sum.inr c => by simp }
  have hreidx : L_lim.reindex eIdx.symm eIdx.symm =
      codimBdyMat L_U' w0 (fun x => L.adj x.1 v₀) (d - 1) (m + 1)
        (fun k x => Fin.lastCases (L.adj x.1 v₀ + bdy x.1) (fun c => E_col c x.1) k)
        (fun k => Fin.lastCases 0 sh_col k) := by
    ext x y
    rcases x with a | k₁ <;> rcases y with b | k₂
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        L_lim, Matrix.of_apply, codimBdyMat, Matrix.fromBlocks_apply₁₁, bdyBoxMat]
      have ha : a.1 < d := by have := a.2; omega
      have hb : b.1 < d := by have := b.2; omega
      simp only [ha, hb, and_self, ↓reduceIte]; rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        codimBdyMat, Matrix.fromBlocks_apply₁₂, genBorderColMat, Matrix.of_apply]
      have ha : a.1 < d := by have := a.2; omega
      refine Fin.lastCases ?_ (fun c => ?_) k₂
      · simp only [Fin.lastCases_last, L_lim, Matrix.of_apply, Fin.val_last, ha, add_zero, lt_irrefl,
          and_false, ↓reduceIte, and_self]; rfl
      · simp only [Fin.lastCases_castSucc, L_lim, Matrix.of_apply, ha, ↓reduceIte]; rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        codimBdyMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, genBorderColMat, Matrix.of_apply]
      have hb : b.1 < d := by have := b.2; omega
      refine Fin.lastCases ?_ (fun c => ?_) k₁
      · simp only [Fin.lastCases_last, L_lim, Matrix.of_apply, Fin.val_last, hb, add_zero, lt_irrefl,
          false_and, ↓reduceIte, and_self]; rfl
      · simp only [Fin.lastCases_castSucc, L_lim, Matrix.of_apply, hb, ↓reduceIte]; rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eIdx, Equiv.coe_fn_mk,
        codimBdyMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      refine Fin.lastCases ?_ (fun c₁ => ?_) k₁ <;> refine Fin.lastCases ?_ (fun c₂ => ?_) k₂
      · simp [L_lim]
      · simp [L_lim]
      · simp [L_lim]
      · simp [L_lim]
  rw [← Matrix.det_reindex_self eIdx.symm, hreidx]; exact hR

private def eCol_4s7 (s : ℕ) (hs : 1 ≤ s) : (Fin (2 * s - 1) ⊕ Unit) ≃ Fin (2 * s) :=
  (Equiv.sumCongr (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1)) (Equiv.refl Unit)).trans
    { toFun := fun
        | Sum.inl k =>
            Fin.lastCases ⟨s - 1, by omega⟩ (fun c =>
              let cm := finProdFinEquiv.symm c
              if cm.2 = 0 then ⟨cm.1.1, by omega⟩ else ⟨(s + 1) + cm.1.1, by omega⟩) k
        | Sum.inr () => ⟨s, by omega⟩
      invFun := fun i =>
        if h1 : i.1 < s - 1 then Sum.inl (finProdFinEquiv (⟨i.1, h1⟩, 0)).castSucc
        else if h2 : i.1 = s - 1 then Sum.inl (Fin.last _)
        else if h3 : i.1 = s then Sum.inr ()
        else Sum.inl (finProdFinEquiv (⟨i.1 - (s + 1), by omega⟩, 1)).castSucc
      left_inv := fun
        | Sum.inl k => Fin.lastCases (by simp) (fun c => by
            dsimp only
            have hcm : (finProdFinEquiv.symm c).2 = 0 ∨ (finProdFinEquiv.symm c).2 = 1 := by
              generalize (finProdFinEquiv.symm c).2 = b; fin_cases b <;> simp
            rcases hcm with h0 | h1
            · simp only [Fin.lastCases_castSucc, h0, ↓reduceIte, (finProdFinEquiv.symm c).1.2, dite_true]
              congr 1; congr 1; apply Equiv.injective finProdFinEquiv.symm
              simp only [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext rfl) h0.symm
            · have hne0 : (finProdFinEquiv.symm c).2 ≠ 0 := by rw [h1]; decide
              have hlt1 : ¬ ((s + 1) + (finProdFinEquiv.symm c).1.1 < s - 1) := by omega
              have hne1 : (s + 1) + (finProdFinEquiv.symm c).1.1 ≠ s - 1 := by omega
              have hne2 : (s + 1) + (finProdFinEquiv.symm c).1.1 ≠ s := by omega
              simp only [Fin.lastCases_castSucc, if_neg hne0, dif_neg hlt1, dif_neg hne1, dif_neg hne2]
              congr 1; congr 1; apply Equiv.injective finProdFinEquiv.symm
              simp only [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext (by dsimp; omega)) h1.symm) k
        | Sum.inr () => by
            have h1 : ¬ (s < s - 1) := by omega
            have h2 : s ≠ s - 1 := by omega
            simp [h1, h2]
      right_inv := fun i => by
        by_cases h1 : i.1 < s - 1
        · simp only [dif_pos h1, Fin.lastCases_castSucc, Equiv.symm_apply_apply, ↓reduceIte]
        · by_cases h2 : i.1 = s - 1
          · simp only [dif_neg h1, dif_pos h2, Fin.lastCases_last]; exact Fin.ext h2.symm
          · by_cases h3 : i.1 = s
            · simp only [dif_neg h1, dif_neg h2, dif_pos h3]; exact Fin.ext h3.symm
            · simp only [dif_neg h1, dif_neg h2, dif_neg h3, Fin.lastCases_castSucc,
                Equiv.symm_apply_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
              exact Fin.ext (by dsimp only; omega) }

private lemma codim2_det_ne_zero_of_splitHankel {U K : Type*} [Fintype U] [DecidableEq U]
    [Field K] [CharP K 2] {s : ℕ} (hs : 1 ≤ s) (w : U → K)
    (fD2 : Fin (s - 1) → U → ZMod 2) (fvstar fu : U → ZMod 2)
    (hsplit : ((splitHankelMat w (s + 1) (s - 1)
      (fun i x => Fin.lastCases (fu x) (fun j : Fin s => if h : j.1 < s - 1 then fD2 ⟨j.1, h⟩ x else fvstar x) i)
      fD2).reindex (Equiv.refl _) finSumFinEquiv).det ≠ 0) :
    ((codim2LimitMat w (2 * s)
      (fun c x =>
        Fin.lastCases (fvstar x) (fun k => fD2 (finProdFinEquiv.symm k).1 x)
          (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c))
      (fun c =>
        Fin.lastCases 0 (fun k => (finProdFinEquiv.symm k).2.1)
          (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c))
      (fun x => fu x + fvstar x)).reindex (Equiv.refl _) (eCol_4s7 s hs)).det ≠ 0 := by
  let C₀ : Fin (s + 1) → U → ZMod 2 :=
    fun i x => Fin.lastCases (fu x) (fun j : Fin s => if h : j.1 < s - 1 then fD2 ⟨j.1, h⟩ x else fvstar x) i
  let M_split_2s : Matrix (Fin (2 * s)) (Fin (2 * s)) K :=
    ((splitHankelMat w (s + 1) (s - 1) C₀ fD2).reindex (Equiv.refl _) finSumFinEquiv).reindex
      (finCongr (by omega : (s + 1) + (s - 1) = 2 * s)) (finCongr (by omega : (s + 1) + (s - 1) = 2 * s))
  let E_add : Matrix (Fin (2 * s)) (Fin (2 * s)) K :=
    Matrix.of fun i j => if i = j then 1 else if i.1 = s - 1 ∧ j.1 = s then 1 else 0
  have hE_add_det : E_add.det = 1 := by
    have htri : E_add.BlockTriangular id := fun i j hij => by
      have hlt : j.1 < i.1 := hij
      have hne : i ≠ j := ne_of_gt hij
      have hnot : ¬ (i.1 = s - 1 ∧ j.1 = s) := by omega
      simp [E_add, hne, hnot]
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ => by simp [E_add]
  have hEq :
      (codim2LimitMat w (2 * s)
        (fun c x =>
          Fin.lastCases (fvstar x) (fun k => fD2 (finProdFinEquiv.symm k).1 x)
            (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c))
        (fun c =>
          Fin.lastCases 0 (fun k => (finProdFinEquiv.symm k).2.1)
            (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c))
        (fun x => fu x + fvstar x)).reindex (Equiv.refl _) (eCol_4s7 s hs) =
      M_split_2s * E_add := by
    ext r j
    have hrv : ((finCongr (by omega : (s + 1) + (s - 1) = 2 * s)).symm r).1 = r.1 := rfl
    have hmul_ne : j.1 ≠ s → (M_split_2s * E_add) r j = M_split_2s r j := fun hj => by
      simp only [Matrix.mul_apply, E_add, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; have hnot : ¬ (k.1 = s - 1 ∧ j.1 = s) := fun ⟨_, h⟩ => hj h
        simp [hkj, hnot]
      · intro h; exact absurd (Finset.mem_univ j) h
    by_cases h1 : j.1 < s - 1
    · rw [hmul_ne (by omega)]
      have he : (eCol_4s7 s hs).symm j = Sum.inl ((finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1)).symm
          (finProdFinEquiv (⟨j.1, h1⟩, 0)).castSucc) := by simp [eCol_4s7, h1]
      have hf : finSumFinEquiv.symm ((finCongr (by omega : (s + 1) + (s - 1) = 2 * s)).symm j) = Sum.inl ⟨j.1, by omega⟩ := by
        apply finSumFinEquiv.injective; simp only [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finSumFinEquiv])
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        he, codim2LimitMat, M_split_2s, hf, splitHankelMat, Matrix.of_apply, Equiv.apply_symm_apply,
        Fin.lastCases_castSucc, Equiv.symm_apply_apply, Fin.val_zero, add_zero, hrv, C₀]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hlt : (⟨j.1, by omega⟩ : Fin (s + 1)) = (⟨j.1, by omega⟩ : Fin s).castSucc := rfl
      rw [hlt, Fin.lastCases_castSucc, dif_pos h1]
    · by_cases h2 : j.1 = s - 1
      · rw [hmul_ne (by omega)]
        have he : (eCol_4s7 s hs).symm j = Sum.inl ((finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1)).symm (Fin.last _)) := by
          simp only [eCol_4s7, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk, dif_neg h1, dif_pos h2,
            Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl]
        have hf : finSumFinEquiv.symm ((finCongr (by omega : (s + 1) + (s - 1) = 2 * s)).symm j) = Sum.inl ⟨s - 1, by omega⟩ := by
          apply finSumFinEquiv.injective; simp only [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finSumFinEquiv, h2])
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
          he, codim2LimitMat, M_split_2s, hf, splitHankelMat, Matrix.of_apply, Equiv.apply_symm_apply,
          Fin.lastCases_last, add_zero, hrv, C₀]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hlt : (⟨s - 1, by omega⟩ : Fin (s + 1)) = (⟨s - 1, by omega⟩ : Fin s).castSucc := rfl
        rw [hlt, Fin.lastCases_castSucc, dif_neg (lt_irrefl _)]
      · by_cases h3 : j.1 = s
        · let k0 : Fin (2 * s) := ⟨s - 1, by omega⟩
          have hk0_ne : k0 ≠ j := fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega
          have hmul_s : (M_split_2s * E_add) r j = M_split_2s r j + M_split_2s r k0 := by
            simp only [Matrix.mul_apply, E_add, Matrix.of_apply]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk0_ne, Finset.mem_univ k0⟩)]
            have hrest : (∑ k ∈ ((Finset.univ : Finset (Fin (2 * s))).erase j).erase k0,
                M_split_2s r k * (if k = j then 1 else if k.1 = s - 1 ∧ j.1 = s then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun k hk => by
                have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                have hkk0 : k ≠ k0 := (Finset.mem_erase.mp hk).1
                have hnot : ¬ (k.1 = s - 1 ∧ j.1 = s) := fun ⟨h, _⟩ => hkk0 (Fin.ext h)
                simp [hkj, hnot]
            rw [hrest, add_zero]; simp [hk0_ne, k0, h3]
          rw [hmul_s]
          have he : (eCol_4s7 s hs).symm j = Sum.inr () := by
            simp only [eCol_4s7, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk, dif_neg h1, dif_neg h2,
              dif_pos h3, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply]
          have hfj : finSumFinEquiv.symm ((finCongr (by omega : (s + 1) + (s - 1) = 2 * s)).symm j) = Sum.inl (Fin.last s) := by
            apply finSumFinEquiv.injective; simp only [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finSumFinEquiv, h3])
          have hfk0 : finSumFinEquiv.symm ((finCongr (by omega : (s + 1) + (s - 1) = 2 * s)).symm k0) = Sum.inl ⟨s - 1, by omega⟩ := by
            apply finSumFinEquiv.injective; simp only [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finSumFinEquiv, k0])
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
            he, codim2LimitMat, M_split_2s, hfj, hfk0, splitHankelMat, Matrix.of_apply,
            ← Finset.sum_add_distrib, hrv, C₀, Fin.lastCases_last]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hlt : (⟨s - 1, by omega⟩ : Fin (s + 1)) = (⟨s - 1, by omega⟩ : Fin s).castSucc := rfl
          rw [hlt, Fin.lastCases_castSucc, dif_neg (lt_irrefl _), tourEntry_add]; ring
        · rw [hmul_ne h3]
          have he : (eCol_4s7 s hs).symm j = Sum.inl ((finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1)).symm
              (finProdFinEquiv (⟨j.1 - (s + 1), by omega⟩, 1)).castSucc) := by simp [eCol_4s7, h1, h2, h3]
          have hf : finSumFinEquiv.symm ((finCongr (by omega : (s + 1) + (s - 1) = 2 * s)).symm j) = Sum.inr ⟨j.1 - (s + 1), by omega⟩ := by
            apply finSumFinEquiv.injective; simp only [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finSumFinEquiv]; omega)
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
            he, codim2LimitMat, M_split_2s, hf, splitHankelMat, Matrix.of_apply, Equiv.apply_symm_apply,
            Fin.lastCases_castSucc, Equiv.symm_apply_apply, Fin.val_one, hrv]
  rw [hEq, Matrix.det_mul, hE_add_det, mul_one, Matrix.det_reindex_self]
  exact hsplit

private lemma conjd_4s_plus_7_q4_witness {R : Type} [Fintype R] [DecidableEq R]
    {s : ℕ} (hs : 1 ≤ s) (L_R : Tournament R) (hcardR : Fintype.card R = 2 * s + 5)
    (vstar_R u_R : R) (hu_ne : u_R ≠ vstar_R) (bdy : R → ZMod 2)
    (fD2 : Fin (s - 1) → R → ZMod 2)
    (PA : {q : {q : R // q ≠ vstar_R} // q ≠ ⟨u_R, hu_ne⟩} → Prop) [DecidablePred PA]
    (hA_card : Fintype.card {q // PA q} = (s + 1) + 1)
    (hB_card : Fintype.card {q // ¬ PA q} = s + 1)
    (hC0_indep : AffColIndep (fun (i : Fin (s + 1)) (x : {q // PA q}) =>
      Fin.lastCases (L_R.adj x.1.1.1 u_R + bdy x.1.1.1)
        (fun j : Fin s => if h : j.1 < s - 1 then fD2 ⟨j.1, h⟩ x.1.1.1 else L_R.adj x.1.1.1 vstar_R + bdy x.1.1.1) i))
    (hC1_indep : AffColIndep (fun (j : Fin (s - 1)) (y : {q // ¬ PA q}) => fD2 j y.1.1.1)) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (wR_Q4 : R → K),
      Function.Injective wR_Q4 ∧
      (codimBdyMat L_R wR_Q4 bdy (2 * s + 1) ((s - 1) * 2)
        (fun k q => fD2 (finProdFinEquiv.symm k).1 q)
        (fun k => (finProdFinEquiv.symm k).2.1)).det ≠ 0 := by
  let R' := {q : R // q ≠ vstar_R}
  have hcardR' : Fintype.card R' = (2 * s + 1) + 3 := by
    have h1 : Fintype.card R' = (Finset.univ.erase vstar_R).card := by
      rw [Fintype.card_subtype]; congr 1; ext q; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardR]; omega
  let u_R' : R' := ⟨u_R, hu_ne⟩
  let R'' := {q : R' // q ≠ u_R'}
  have hcardR'' : Fintype.card R'' = 2 * s + 3 := by
    have h1 : Fintype.card R'' = (Finset.univ.erase u_R').card := by
      rw [Fintype.card_subtype]; congr 1; ext q; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardR']; omega
  let A_sub := {q : R'' // PA q}
  let B_sub := {q : R'' // ¬ PA q}
  let C₀ : Fin (s + 1) → R'' → ZMod 2 := fun i x =>
    Fin.lastCases (L_R.adj x.1.1 u_R + bdy x.1.1)
      (fun j : Fin s => if h : j.1 < s - 1 then fD2 ⟨j.1, h⟩ x.1.1 else L_R.adj x.1.1 vstar_R + bdy x.1.1) i
  let C₁ : Fin (s - 1) → R'' → ZMod 2 := fun j x => fD2 j x.1.1
  let _ : CharP (GenField (2 * s + 3) (ZMod 2)) 2 := charP_genField_zmod2 (2 * s + 3)
  let eA_fin : Fin (s + 2) ≃ A_sub := (Fintype.equivFinOfCardEq hA_card).symm
  let eB_fin : Fin (s + 1) ≃ B_sub := (Fintype.equivFinOfCardEq hB_card).symm
  let ιA : A_sub ↪ Fin (2 * s + 3) :=
    ⟨fun x => ⟨(eA_fin.symm x).1, by omega⟩, fun x₁ x₂ h => eA_fin.symm.injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  let ιB : B_sub ↪ Fin (2 * s + 3) :=
    ⟨fun y => ⟨(s + 2) + (eB_fin.symm y).1, by omega⟩,
     fun y₁ y₂ h => eB_fin.symm.injective (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))⟩
  let wA : A_sub → GenField (2 * s + 3) (ZMod 2) := fun x => genNodes (2 * s + 3) (ZMod 2) (ιA x)
  let wB : B_sub → GenField (2 * s + 3) (ZMod 2) := fun y => genNodes (2 * s + 3) (ZMod 2) (ιB y)
  have hwA_inj : Function.Injective wA := (genNodes_injective _ _).comp ιA.injective
  have hwB_inj : Function.Injective wB := (genNodes_injective _ _).comp ιB.injective
  have hwB_ne : ∀ y : B_sub, wB y ≠ 0 := fun y => genNodes_zmod2_ne_zero (2 * s + 3) (ιB y)
  have hTL_ne : (hankelBorderMat wA (s + 1) (fun c x => C₀ c x.1)).det ≠ 0 :=
    det_hankelBorder_ne_zero eA_fin hwA_inj _ hC0_indep
  have hBR_ne : (hankelBorderMat wB (s - 1) (fun c y => C₁ c y.1)).det ≠ 0 := by
    by_cases hs1 : s - 1 = 0
    · have : IsEmpty (Fin (s - 1)) := by rw [hs1]; infer_instance
      rw [Matrix.det_isEmpty]; exact one_ne_zero
    · rw [det_hankelBorderMat_eq_det_HmatSq]
      have hwitB := det_WtildeE_ne_zero (s - 1) (by omega) B_sub (by change s - 1 + 1 ≤ Fintype.card {q // ¬ PA q}; rw [hB_card]; omega) (fun c y => C₁ c y.1) hC1_indep
      have hB_emb := @HmatSq_embed_genField B_sub _ _ (s - 1) 1 (fun c y => C₁ c y.1) hwitB (2 * s + 3) ιB
      have hfunB : (fun y : B_sub => genNodes (2 * s + 3) (ZMod 2) (ιB y)) = wB := rfl
      rw [hfunB] at hB_emb; exact hB_emb
  rcases block_tri_t_infty_reduction PA hA_card hB_card (by omega) C₀ C₁ wA hwA_inj wB hwB_inj hwB_ne hTL_ne hBR_ne with
    ⟨wR'', hwR'', hH_split_ne⟩
  let L_R' := inducedTournament L_R (fun q => q ≠ vstar_R)
  let E₂_flat : Fin ((s - 1) * 2) → R → ZMod 2 := fun k q => fD2 (finProdFinEquiv.symm k).1 q
  let sh₂_flat : Fin ((s - 1) * 2) → ℕ := fun k => (finProdFinEquiv.symm k).2.1
  let E_R' : Fin ((s - 1) * 2 + 1) → R' → ZMod 2 :=
    fun k x => Fin.lastCases (L_R.adj x.1 vstar_R + bdy x.1) (fun c => E₂_flat c x.1) k
  let sh_R' : Fin ((s - 1) * 2 + 1) → ℕ := fun k => Fin.lastCases 0 sh₂_flat k
  let eCol_H2s : (Fin (2 * s - 1) ⊕ Unit) ≃ Fin (2 * s) := eCol_4s7 s hs
  have hH2s_ne :
      ((codim2LimitMat wR'' (2 * s)
        (fun c (x : R'') => E_R' (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c) x.1)
        (fun c => sh_R' (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c))
        (fun x => L_R'.adj x.1 u_R' + L_R.adj x.1.1 vstar_R)).reindex (Equiv.refl _) eCol_H2s).det ≠ 0 := by
    have hmat := codim2_det_ne_zero_of_splitHankel hs wR'' C₁
      (fun x => L_R.adj x.1.1 vstar_R + bdy x.1.1)
      (fun x => L_R.adj x.1.1 u_R + bdy x.1.1) hH_split_ne
    have harg : (fun x : R'' => L_R'.adj x.1 u_R' + L_R.adj x.1.1 vstar_R) =
        (fun x : R'' => (L_R.adj x.1.1 u_R + bdy x.1.1) + (L_R.adj x.1.1 vstar_R + bdy x.1.1)) := by
      funext x
      have h2 : bdy x.1.1 + bdy x.1.1 = 0 := by
        have : ∀ z : ZMod 2, z + z = 0 := by decide
        exact this _
      simp only [L_R', inducedTournament, u_R']
      calc L_R.adj x.1.1 u_R + L_R.adj x.1.1 vstar_R
          = (L_R.adj x.1.1 u_R + L_R.adj x.1.1 vstar_R) + (bdy x.1.1 + bdy x.1.1) := by rw [h2, add_zero]
        _ = (L_R.adj x.1.1 u_R + bdy x.1.1) + (L_R.adj x.1.1 vstar_R + bdy x.1.1) := by ring
    rw [harg]; exact hmat
  rcases codim2_bdy_inf_reduction L_R' (fun x => L_R.adj x.1 vstar_R) (by omega : 1 ≤ 2 * s)
    u_R' hcardR''
    (fun c x => E_R' (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c) x)
    (fun c => sh_R' (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c))
    (fun c => by
      dsimp only [sh_R']
      refine Fin.lastCases (by simp only [Fin.lastCases_last]; omega) (fun k => ?_) (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c)
      simp only [Fin.lastCases_castSucc]; have := (finProdFinEquiv.symm k).2.2; dsimp [sh₂_flat]; omega)
    wR'' hwR'' eCol_H2s hH2s_ne with ⟨wR', hwR', hR2s4_pre⟩
  have hR2s4_det : (codimBdyMat L_R' wR' (fun x => L_R.adj x.1 vstar_R) (2 * s + 1 - 1) ((s - 1) * 2 + 1)
      E_R' sh_R').det ≠ 0 := by
    let eR4 : (Fin (2 * s + 1) ⊕ Fin (2 * s - 1)) ≃ (Fin (2 * s + 1 - 1 + 1) ⊕ Fin ((s - 1) * 2 + 1)) :=
      Equiv.sumCongr (finCongr (by omega)) (finCongr (by omega))
    have hEq : codimBdyMat L_R' wR' (fun x => L_R.adj x.1 vstar_R) (2 * s + 1 - 1) ((s - 1) * 2 + 1) E_R' sh_R' =
        (codimBdyMat L_R' wR' (fun x => L_R.adj x.1 vstar_R) (2 * s) (2 * s - 1)
          (fun c x => E_R' (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c) x)
          (fun c => sh_R' (finCongr (by omega : 2 * s - 1 = (s - 1) * 2 + 1) c))).reindex eR4 eR4 := by
      ext x y
      rcases x with a | c <;> rcases y with b | c' <;>
        simp [codimBdyMat, bdyBoxMat, genBorderColMat, eR4]
    rw [hEq, Matrix.det_reindex_self]; exact hR2s4_pre
  rcases codim4_to_codim2_inf_reduction L_R bdy (by omega : 2 ≤ 2 * s + 1)
    vstar_R hcardR' E₂_flat sh₂_flat
    (fun c => by have := (finProdFinEquiv.symm c).2.2; dsimp [sh₂_flat]; omega)
    wR' hwR' hR2s4_det with ⟨wR_Q4, hwR_Q4, hQ4_det⟩
  exact ⟨_, inferInstance, inferInstance, wR_Q4, hwR_Q4, hQ4_det⟩

private lemma conjd_4s_plus_7_partition {s : ℕ} (hs : 1 ≤ s) (L : Tournament (Fin (4 * s + 7))) :
    ∃ (B₁ B₂ B₃ B₄' : Finset (Fin (4 * s + 7))) (r₁ r₂ : Fin (4 * s + 7))
      (eD_all : Fin s ≃ {v : Fin (4 * s + 7) // v ∈ B₄'.erase r₂}),
      B₁.card = s + 2 ∧ B₂.card = s + 2 ∧ B₃.card = s + 2 ∧ B₄'.card = s + 1 ∧
      Disjoint B₁ B₂ ∧ Disjoint B₁ B₃ ∧ Disjoint B₁ B₄' ∧ Disjoint B₂ B₃ ∧ Disjoint B₂ B₄' ∧ Disjoint B₃ B₄' ∧
      (∀ x : Fin (4 * s + 7), x ∈ B₁ ∨ x ∈ B₂ ∨ x ∈ B₃ ∨ x ∈ B₄') ∧
      r₁ ∈ B₂ ∧ r₂ ∈ B₄' ∧
      (blockDet (Matrix.of L.adj) B₁ B₂ + blockDet (Matrix.of (fun u v => L.adj v u)) B₁ B₂ = 1) ∧
      (blockDet (Matrix.of L.adj) B₃ B₂ + blockDet (Matrix.of (fun u v => L.adj v u)) B₃ B₂ = 1) ∧
      AffColIndep (fun (i : Fin (s + 1)) (x : {v : Fin (4 * s + 7) // v ∈ B₁}) =>
        Fin.lastCases (L.adj x.1 r₂) (fun j => L.adj x.1 (eD_all j).1 + L.adj x.1 r₂) i) ∧
      AffColIndep (fun (i : Fin (s + 1)) (x : {v : Fin (4 * s + 7) // v ∈ B₃}) =>
        Fin.lastCases (L.adj x.1 r₂) (fun j => L.adj x.1 (eD_all j).1 + L.adj x.1 r₂) i) := by
  -- Step 1: Adjoin a dummy source `u₀ = Fin.last (4s + 7)` to form `(4s + 8)`-tournament `Lhat`!
  let k := s + 2
  have hNhat : 4 * s + 8 = 4 * k := by omega
  let eHat : Fin (4 * k) ≃ Fin (4 * s + 7 + 1) := finCongr (by omega)
  let u₀ : Fin (4 * s + 7 + 1) := Fin.last (4 * s + 7)
  let Lhat : Tournament (Fin (4 * s + 7 + 1)) :=
    { adj := fun x y =>
        if hx : x = u₀ then if y = u₀ then 0 else 1
        else if hy : y = u₀ then 0
        else L.adj ⟨x.1, by have := x.2; have : x.1 ≠ 4 * s + 7 := fun h => hx (Fin.ext h); omega⟩
                   ⟨y.1, by have := y.2; have : y.1 ≠ 4 * s + 7 := fun h => hy (Fin.ext h); omega⟩
      irrefl := fun x => by
        by_cases hx : x = u₀
        · simp [hx]
        · simp [hx, L.irrefl]
      complete := fun x y hxy => by
        by_cases hx : x = u₀
        · subst hx; simp [hxy.symm]
        · by_cases hy : y = u₀
          · subst hy; simp [hx]
          · simp only [dif_neg hx, dif_neg hy]
            exact L.complete _ _ fun h => hxy (Fin.ext (by simpa using congrArg Fin.val h)) }
  let Lhat_k : Tournament (Fin (4 * k)) :=
    ⟨fun x y => Lhat.adj (eHat x) (eHat y), fun x => Lhat.irrefl (eHat x),
     fun x y h => Lhat.complete (eHat x) (eHat y) (fun h' => h (eHat.injective h'))⟩
  rcases (g4_cycle_parity_thm (by omega : 1 ≤ k) Lhat_k).2 with ⟨col, hcol_mem⟩
  simp only [g4Cycles, Finset.mem_filter] at hcol_mem
  have hcol_card : ∀ c : ZMod 4, (colorClass col c).card = k := mem_ord4Part.mp (Finset.mem_filter.mp hcol_mem.1).1
  have hcol_g : ∀ c : ZMod 4,
      blockDet (Matrix.of Lhat_k.adj) (colorClass col c) (colorClass col (c + 1)) +
      blockDet (Matrix.of (fun x y => Lhat_k.adj y x)) (colorClass col c) (colorClass col (c + 1)) = 1 := by
    intro c
    have hprod := hcol_mem.2; unfold g4Weight at hprod
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 (blockDet (Matrix.of Lhat_k.adj) (colorClass col c) (colorClass col (c + 1)) +
      blockDet (Matrix.of (fun x y => Lhat_k.adj y x)) (colorClass col c) (colorClass col (c + 1))) with h0 | h1
    · exfalso; rw [Finset.prod_eq_zero (Finset.mem_univ c) h0] at hprod; exact zero_ne_one hprod
    · exact h1
  let c_u0 : ZMod 4 := col (eHat.symm u₀)
  let rot : ZMod 4 → ZMod 4 := fun c => c + (c_u0 - 3)
  let Bhat : ZMod 4 → Finset (Fin (4 * s + 7 + 1)) := fun c => (colorClass col (rot c)).image eHat
  have hBhat_card : ∀ c : ZMod 4, (Bhat c).card = s + 2 := fun c => by
    rw [Finset.card_image_of_injective _ eHat.injective, hcol_card (rot c)]
  have hBhat_disj : ∀ c₁ c₂ : ZMod 4, c₁ ≠ c₂ → Disjoint (Bhat c₁) (Bhat c₂) := fun c₁ c₂ hne => by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u₂, hu₂, heq⟩
    have hu : u₁ = u₂ := eHat.injective heq.symm; subst hu
    have hr : rot c₁ = rot c₂ := (Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2
    exact hne (by simp only [rot] at hr; exact add_right_cancel hr)
  have hu0_B3 : u₀ ∈ Bhat 3 := by
    refine Finset.mem_image.mpr ⟨eHat.symm u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eHat.apply_symm_apply u₀⟩
    simp only [rot, c_u0]; ring
  have hBhat_g : ∀ c : ZMod 4,
      blockDet (Matrix.of Lhat.adj) (Bhat c) (Bhat (c + 1)) +
      blockDet (Matrix.of (fun x y => Lhat.adj y x)) (Bhat c) (Bhat (c + 1)) = 1 := fun c => by
    have hrot : rot (c + 1) = rot c + 1 := by simp only [rot]; ring
    let e1 : Fin k ≃ colorClass col (rot c) := (Fintype.equivFinOfCardEq (by simp [hcol_card (rot c)])).symm
    let e2 : Fin k ≃ colorClass col (rot c + 1) := (Fintype.equivFinOfCardEq (by simp [hcol_card (rot c + 1)])).symm
    let e1' : Fin k ≃ Bhat c := e1.trans
      { toFun := fun u => ⟨eHat u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩
        invFun := fun v => ⟨eHat.symm v.1, by rcases Finset.mem_image.mp v.2 with ⟨u, hu, heq⟩; simpa [← heq] using hu⟩
        left_inv := fun _ => Subtype.ext (eHat.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (eHat.apply_symm_apply _) }
    let e2' : Fin k ≃ Bhat (c + 1) := e2.trans
      { toFun := fun u => ⟨eHat u.1, Finset.mem_image.mpr ⟨u.1, hrot.symm ▸ u.2, rfl⟩⟩
        invFun := fun v => ⟨eHat.symm v.1, by rcases Finset.mem_image.mp v.2 with ⟨u, hu, heq⟩; rw [hrot] at hu; simpa [← heq] using hu⟩
        left_inv := fun _ => Subtype.ext (eHat.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (eHat.apply_symm_apply _) }
    rw [blockDet_eq_det _ (Bhat c) (Bhat (c + 1)) e1' e2', blockDet_eq_det _ (Bhat c) (Bhat (c + 1)) e1' e2']
    have hEq := hcol_g (rot c)
    rw [blockDet_eq_det _ (colorClass col (rot c)) (colorClass col (rot c + 1)) e1 e2,
      blockDet_eq_det _ (colorClass col (rot c)) (colorClass col (rot c + 1)) e1 e2] at hEq
    exact hEq
  let proj : Finset (Fin (4 * s + 7 + 1)) → Finset (Fin (4 * s + 7)) := fun S =>
    Finset.univ.filter fun v : Fin (4 * s + 7) => v.castSucc ∈ S
  have hproj_card : ∀ S : Finset (Fin (4 * s + 7 + 1)), u₀ ∉ S → (proj S).card = S.card := fun S hnot => by
    refine Finset.card_bij (fun v _ => v.castSucc) (fun _ hv => (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h => Fin.castSucc_injective _ h) (fun x hx => ?_)
    have hx_ne : x ≠ u₀ := fun h => hnot (h ▸ hx)
    have hlt : x.1 < 4 * s + 7 := by have := x.2; have : x.1 ≠ 4 * s + 7 := fun h => hx_ne (Fin.ext h); omega
    exact ⟨⟨x.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact hx⟩, Fin.ext rfl⟩
  let B₁ := proj (Bhat 0)
  let B₂ := proj (Bhat 1)
  let B₃ := proj (Bhat 2)
  let B₄' := proj ((Bhat 3).erase u₀)
  have hB₁_card : B₁.card = s + 2 := by
    rw [hproj_card _ (fun h => Finset.disjoint_left.mp (hBhat_disj 0 3 (by decide)) h hu0_B3), hBhat_card 0]
  have hB₂_card : B₂.card = s + 2 := by
    rw [hproj_card _ (fun h => Finset.disjoint_left.mp (hBhat_disj 1 3 (by decide)) h hu0_B3), hBhat_card 1]
  have hB₃_card : B₃.card = s + 2 := by
    rw [hproj_card _ (fun h => Finset.disjoint_left.mp (hBhat_disj 2 3 (by decide)) h hu0_B3), hBhat_card 2]
  have hB₄'_card : B₄'.card = s + 1 := by
    rw [hproj_card _ (Finset.notMem_erase u₀ _), Finset.card_erase_of_mem hu0_B3, hBhat_card 3]; omega
  have hB_disj : ∀ (c₁ c₂ : Fin 4), c₁ ≠ c₂ →
      Disjoint (match c₁ with | 0 => B₁ | 1 => B₂ | 2 => B₃ | 3 => B₄')
               (match c₂ with | 0 => B₁ | 1 => B₂ | 2 => B₃ | 3 => B₄') := by
    intro c₁ c₂ hne
    have hsub3 : ∀ v ∈ B₄', v.castSucc ∈ Bhat 3 := fun v hv => (Finset.mem_erase.mp (Finset.mem_filter.mp hv).2).2
    fin_cases c₁ <;> fin_cases c₂ <;> try (exact absurd rfl hne)
    all_goals (rw [Finset.disjoint_left]; intro v h1 h2)
    · exact Finset.disjoint_left.mp (hBhat_disj 0 1 (by decide)) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact Finset.disjoint_left.mp (hBhat_disj 0 2 (by decide)) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact Finset.disjoint_left.mp (hBhat_disj 0 3 (by decide)) (Finset.mem_filter.mp h1).2 (hsub3 v h2)
    · exact Finset.disjoint_left.mp (hBhat_disj 1 0 (by decide)) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact Finset.disjoint_left.mp (hBhat_disj 1 2 (by decide)) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact Finset.disjoint_left.mp (hBhat_disj 1 3 (by decide)) (Finset.mem_filter.mp h1).2 (hsub3 v h2)
    · exact Finset.disjoint_left.mp (hBhat_disj 2 0 (by decide)) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact Finset.disjoint_left.mp (hBhat_disj 2 1 (by decide)) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact Finset.disjoint_left.mp (hBhat_disj 2 3 (by decide)) (Finset.mem_filter.mp h1).2 (hsub3 v h2)
    · exact Finset.disjoint_left.mp (hBhat_disj 3 0 (by decide)) (hsub3 v h1) (Finset.mem_filter.mp h2).2
    · exact Finset.disjoint_left.mp (hBhat_disj 3 1 (by decide)) (hsub3 v h1) (Finset.mem_filter.mp h2).2
    · exact Finset.disjoint_left.mp (hBhat_disj 3 2 (by decide)) (hsub3 v h1) (Finset.mem_filter.mp h2).2
  have hcover : ∀ x : Fin (4 * s + 7), x ∈ B₁ ∨ x ∈ B₂ ∨ x ∈ B₃ ∨ x ∈ B₄' := fun x => by
    have hcx : col (eHat.symm x.castSucc) = rot 0 ∨ col (eHat.symm x.castSucc) = rot 1 ∨
        col (eHat.symm x.castSucc) = rot 2 ∨ col (eHat.symm x.castSucc) = rot 3 := by
      have : ∀ z c0 : ZMod 4, z = 0 + (c0 - 3) ∨ z = 1 + (c0 - 3) ∨ z = 2 + (c0 - 3) ∨ z = 3 + (c0 - 3) := by decide
      exact this _ _
    have hmem_Bhat : ∀ c : ZMod 4, col (eHat.symm x.castSucc) = rot c → x.castSucc ∈ Bhat c := fun c hc =>
      Finset.mem_image.mpr ⟨eHat.symm x.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, eHat.apply_symm_apply _⟩
    rcases hcx with h0 | h1 | h2 | h3
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_Bhat 0 h0⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_Bhat 1 h1⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_Bhat 2 h2⟩)))
    · have hx_ne : x.castSucc ≠ u₀ := fun h => by have := congrArg Fin.val h; simp [u₀] at this; omega
      exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hx_ne, hmem_Bhat 3 h3⟩⟩)))
  rcases Finset.card_pos.mp (by rw [hB₂_card]; omega : 0 < B₂.card) with ⟨r₁, hr₁⟩
  rcases Finset.card_pos.mp (by rw [hB₄'_card]; omega : 0 < B₄'.card) with ⟨r₂, hr₂⟩
  let D₁ := B₂.erase r₁
  let D_all := B₄'.erase r₂
  have hD₁_card : D₁.card = s + 1 := by rw [Finset.card_erase_of_mem hr₁, hB₂_card]; omega
  have hD_all_card : D_all.card = s := by rw [Finset.card_erase_of_mem hr₂, hB₄'_card]; omega
  let eD₁ : Fin (s + 1) ≃ {v : Fin (4 * s + 7) // v ∈ D₁} := (Fintype.equivFinOfCardEq (by simp [hD₁_card])).symm
  let eD_all : Fin s ≃ {v : Fin (4 * s + 7) // v ∈ D_all} := (Fintype.equivFinOfCardEq (by simp [hD_all_card])).symm
  have hLhat_cast : ∀ x y : Fin (4 * s + 7), Lhat.adj x.castSucc y.castSucc = L.adj x y := fun x y => by
    have hx : x.castSucc ≠ u₀ := fun h => by have := congrArg Fin.val h; simp [u₀] at this; omega
    have hy : y.castSucc ≠ u₀ := fun h => by have := congrArg Fin.val h; simp [u₀] at this; omega
    simp [Lhat, dif_neg hx, dif_neg hy]
  have hLhat_u0 : ∀ x : Fin (4 * s + 7), Lhat.adj x.castSucc u₀ = 0 := fun x => by
    have hx : x.castSucc ≠ u₀ := fun h => by have := congrArg Fin.val h; simp [u₀] at this; omega
    simp [Lhat, dif_neg hx]
  let eB3_hat : Fin (s + 1) ≃ {v : Fin (4 * s + 7 + 1) // v ∈ (Bhat 3).erase r₂.castSucc} :=
    { toFun := Fin.lastCases ⟨u₀, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [u₀] at this; omega, hu0_B3⟩⟩
        (fun j => ⟨(eD_all j).1.castSucc, Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp (eD_all j).2).1 (Fin.castSucc_injective _ h),
           (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (eD_all j).2).2).2).2⟩⟩)
      invFun := fun v =>
        if hv : v.1 = u₀ then Fin.last s
        else
          have hlt : v.1.1 < 4 * s + 7 := by have := v.1.2; have : v.1.1 ≠ 4 * s + 7 := fun h => hv (Fin.ext h); omega
          have hmem : (⟨v.1.1, hlt⟩ : Fin (4 * s + 7)) ∈ D_all :=
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp v.2).1 (Fin.ext (by simpa using congrArg Fin.val h)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hv, (Finset.mem_erase.mp v.2).2⟩⟩⟩
          (eD_all.symm ⟨⟨v.1.1, hlt⟩, hmem⟩).castSucc
      left_inv := fun i => Fin.lastCases (by simp) (fun j => by
        have hne : (eD_all j).1.castSucc ≠ u₀ := fun h => by have := congrArg Fin.val h; simp [u₀] at this; omega
        simp only [Fin.lastCases_castSucc, dif_neg hne]
        congr 1; apply eD_all.injective; apply Subtype.ext; simp) i
      right_inv := fun v => by
        by_cases hv : v.1 = u₀
        · simp [hv]; exact Subtype.ext hv.symm
        · simp only [dif_neg hv, Fin.lastCases_castSucc]; apply Subtype.ext; apply Fin.ext; simp }
  have hr₂_Bhat3 : r₂.castSucc ∈ Bhat 3 := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₂).2).2
  have hInd₁ : AffColIndep (fun (i : Fin (s + 1)) (x : {v : Fin (4 * s + 7) // v ∈ B₁}) =>
      Fin.lastCases (L.adj x.1 r₂) (fun j => L.adj x.1 (eD_all j).1 + L.adj x.1 r₂) i) := by
    have h03 : blockDet (Matrix.of Lhat.adj) (Bhat 0) (Bhat 3) +
        blockDet (Matrix.of (fun u v => Lhat.adj v u)) (Bhat 0) (Bhat 3) = 1 := by
      rw [g_symm_finset Lhat (Bhat 0) (Bhat 3) (by rw [hBhat_card 0, hBhat_card 3])]; exact hBhat_g 3
    have hind := affColIndep_of_gInd_eq_one Lhat (Bhat 0) (Bhat 3) (hBhat_disj 0 3 (by decide))
      (hBhat_card 0) (hBhat_card 3) h03 r₂.castSucc hr₂_Bhat3 eB3_hat
    intro c α hrel
    refine hind c α fun v => ?_
    have hv_ne : v.1 ≠ u₀ := fun h => Finset.disjoint_left.mp (hBhat_disj 0 3 (by decide)) v.2 (h ▸ hu0_B3)
    have hlt : v.1.1 < 4 * s + 7 := by have := v.1.2; have : v.1.1 ≠ 4 * s + 7 := fun h => hv_ne (Fin.ext h); omega
    let v' : {x : Fin (4 * s + 7) // x ∈ B₁} := ⟨⟨v.1.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
    have hv_eq : v'.1.castSucc = v.1 := Fin.ext rfl
    have hrv := hrel v'
    convert hrv using 2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; dsimp only; rw [← hv_eq]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [eB3_hat, Equiv.coe_fn_mk, Fin.lastCases_last, hLhat_u0, hLhat_cast, zero_add]
    · simp only [eB3_hat, Equiv.coe_fn_mk, Fin.lastCases_castSucc, hLhat_cast]
  have hInd₃ : AffColIndep (fun (i : Fin (s + 1)) (x : {v : Fin (4 * s + 7) // v ∈ B₃}) =>
      Fin.lastCases (L.adj x.1 r₂) (fun j => L.adj x.1 (eD_all j).1 + L.adj x.1 r₂) i) := by
    have hind := affColIndep_of_gInd_eq_one Lhat (Bhat 2) (Bhat 3) (hBhat_disj 2 3 (by decide))
      (hBhat_card 2) (hBhat_card 3) (hBhat_g 2) r₂.castSucc hr₂_Bhat3 eB3_hat
    intro c α hrel
    refine hind c α fun v => ?_
    have hv_ne : v.1 ≠ u₀ := fun h => Finset.disjoint_left.mp (hBhat_disj 2 3 (by decide)) v.2 (h ▸ hu0_B3)
    have hlt : v.1.1 < 4 * s + 7 := by have := v.1.2; have : v.1.1 ≠ 4 * s + 7 := fun h => hv_ne (Fin.ext h); omega
    let v' : {x : Fin (4 * s + 7) // x ∈ B₃} := ⟨⟨v.1.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
    have hv_eq : v'.1.castSucc = v.1 := Fin.ext rfl
    have hrv := hrel v'
    convert hrv using 2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; dsimp only; rw [← hv_eq]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [eB3_hat, Equiv.coe_fn_mk, Fin.lastCases_last, hLhat_u0, hLhat_cast, zero_add]
    · simp only [eB3_hat, Equiv.coe_fn_mk, Fin.lastCases_castSucc, hLhat_cast]
  have hB12_g : blockDet (Matrix.of L.adj) B₁ B₂ + blockDet (Matrix.of (fun u v => L.adj v u)) B₁ B₂ = 1 := by
    let e0 : Fin k ≃ B₁ := (Fintype.equivFinOfCardEq (by simp [hB₁_card, k])).symm
    let e1 : Fin k ≃ B₂ := (Fintype.equivFinOfCardEq (by simp [hB₂_card, k])).symm
    let e0' : Fin k ≃ Bhat 0 := e0.trans
      { toFun := fun v => ⟨v.1.castSucc, (Finset.mem_filter.mp v.2).2⟩
        invFun := fun x =>
          have hne : x.1 ≠ u₀ := fun h => Finset.disjoint_left.mp (hBhat_disj 0 3 (by decide)) x.2 (h ▸ hu0_B3)
          have hlt : x.1.1 < 4 * s + 7 := by have := x.1.2; have : x.1.1 ≠ 4 * s + 7 := fun h => hne (Fin.ext h); omega
          ⟨⟨x.1.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => Subtype.ext (Fin.ext rfl)
        right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
    let e1' : Fin k ≃ Bhat 1 := e1.trans
      { toFun := fun v => ⟨v.1.castSucc, (Finset.mem_filter.mp v.2).2⟩
        invFun := fun x =>
          have hne : x.1 ≠ u₀ := fun h => Finset.disjoint_left.mp (hBhat_disj 1 3 (by decide)) x.2 (h ▸ hu0_B3)
          have hlt : x.1.1 < 4 * s + 7 := by have := x.1.2; have : x.1.1 ≠ 4 * s + 7 := fun h => hne (Fin.ext h); omega
          ⟨⟨x.1.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => Subtype.ext (Fin.ext rfl)
        right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
    rw [blockDet_eq_det _ B₁ B₂ e0 e1, blockDet_eq_det _ B₁ B₂ e0 e1]
    have hEq : blockDet (Matrix.of Lhat.adj) (Bhat 0) (Bhat 1) +
        blockDet (Matrix.of (fun u v => Lhat.adj v u)) (Bhat 0) (Bhat 1) = 1 := hBhat_g 0
    rw [blockDet_eq_det _ (Bhat 0) (Bhat 1) e0' e1', blockDet_eq_det _ (Bhat 0) (Bhat 1) e0' e1'] at hEq
    convert hEq using 2 <;> (congr 1; ext i j; simp [e0', e1', hLhat_cast])
  have hB32_g : blockDet (Matrix.of L.adj) B₃ B₂ + blockDet (Matrix.of (fun u v => L.adj v u)) B₃ B₂ = 1 := by
    let e2 : Fin k ≃ B₃ := (Fintype.equivFinOfCardEq (by simp [hB₃_card, k])).symm
    let e1 : Fin k ≃ B₂ := (Fintype.equivFinOfCardEq (by simp [hB₂_card, k])).symm
    let e2' : Fin k ≃ Bhat 2 := e2.trans
      { toFun := fun v => ⟨v.1.castSucc, (Finset.mem_filter.mp v.2).2⟩
        invFun := fun x =>
          have hne : x.1 ≠ u₀ := fun h => Finset.disjoint_left.mp (hBhat_disj 2 3 (by decide)) x.2 (h ▸ hu0_B3)
          have hlt : x.1.1 < 4 * s + 7 := by have := x.1.2; have : x.1.1 ≠ 4 * s + 7 := fun h => hne (Fin.ext h); omega
          ⟨⟨x.1.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => Subtype.ext (Fin.ext rfl)
        right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
    let e1' : Fin k ≃ Bhat 1 := e1.trans
      { toFun := fun v => ⟨v.1.castSucc, (Finset.mem_filter.mp v.2).2⟩
        invFun := fun x =>
          have hne : x.1 ≠ u₀ := fun h => Finset.disjoint_left.mp (hBhat_disj 1 3 (by decide)) x.2 (h ▸ hu0_B3)
          have hlt : x.1.1 < 4 * s + 7 := by have := x.1.2; have : x.1.1 ≠ 4 * s + 7 := fun h => hne (Fin.ext h); omega
          ⟨⟨x.1.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => Subtype.ext (Fin.ext rfl)
        right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
    rw [blockDet_eq_det _ B₃ B₂ e2 e1, blockDet_eq_det _ B₃ B₂ e2 e1]
    have hEq : blockDet (Matrix.of Lhat.adj) (Bhat 2) (Bhat 1) +
        blockDet (Matrix.of (fun u v => Lhat.adj v u)) (Bhat 2) (Bhat 1) = 1 := by
      rw [g_symm_finset Lhat (Bhat 2) (Bhat 1) (by rw [hBhat_card 2, hBhat_card 1])]; exact hBhat_g 1
    rw [blockDet_eq_det _ (Bhat 2) (Bhat 1) e2' e1', blockDet_eq_det _ (Bhat 2) (Bhat 1) e2' e1'] at hEq
    convert hEq using 2 <;> (congr 1; ext i j; simp [e2', e1', hLhat_cast])
  exact ⟨B₁, B₂, B₃, B₄', r₁, r₂, eD_all, hB₁_card, hB₂_card, hB₃_card, hB₄'_card,
    hB_disj 0 1 (by decide), hB_disj 0 2 (by decide), hB_disj 0 3 (by decide),
    hB_disj 1 2 (by decide), hB_disj 1 3 (by decide), hB_disj 2 3 (by decide),
    hcover, hr₁, hr₂, hB12_g, hB32_g, hInd₁, hInd₃⟩

set_option maxHeartbeats 1600000 in
/-- **Theorem 1.23 (`conjd_4s_plus_7`, ALL `s ≥ 1`, i.e., `N = 11, 15, 19, 23, ...`, 100% Pure Math):**
For EVERY integer `s ≥ 1` and EVERY tournament `L` on `N = 4s + 7` vertices, the bilinear form
`B_{4s + 7, L}` on `P_{4s + 2, 2}` is non-degenerate over BOTH `𝔽₂(w₁, ..., w_N)` AND `ℚ(w₁, ..., w_N)`! -/
theorem conjd_4s_plus_7 {s : ℕ} (hs : 1 ≤ s) (L : Tournament (Fin (4 * s + 7))) :
    (biformMat L (genNodes (4 * s + 7) (ZMod 2)) (4 * s + 2) 2).det ≠ 0 ∧
    (biformMat L (genNodes (4 * s + 7) ℚ) (4 * s + 2) 2).det ≠ 0 := by
  rcases conjd_4s_plus_7_partition hs L with
    ⟨B₁, B₂, B₃, B₄', r₁, r₂, eD_all, hB₁_card, hB₂_card, hB₃_card, hB₄'_card,
     hB12_disj, hB13_disj, hB14_disj, hB23_disj, hB24_disj, hB34_disj,
     hcover, hr₁, hr₂, hB12_g, hB32_g, hInd₁, hInd₃⟩
  let D₁ := B₂.erase r₁
  have hD₁_card : D₁.card = s + 1 := by rw [Finset.card_erase_of_mem hr₁, hB₂_card]; omega
  let eD₁ : Fin (s + 1) ≃ {v : Fin (4 * s + 7) // v ∈ D₁} := (Fintype.equivFinOfCardEq (by simp [hD₁_card])).symm
  let D_all := B₄'.erase r₂
  have hD_all_card : D_all.card = s := by rw [Finset.card_erase_of_mem hr₂, hB₄'_card]; omega
  -- Apply **Lemma 2.1 (`b1_b3_discrepancy_lemma`)** to extract `(u, A, B, vstar, eD₂)`!
  rcases b1_b3_discrepancy_lemma L hs B₁ B₃ D_all r₂ hB₁_card hB₃_card hD_all_card hB13_disj eD_all hInd₁ hInd₃ with
    ⟨u, A, B, vstar, hvstar_D, eD₂, hu_13, hu_notA, hu_notB, hAB_disj, hAB_union, hA_card, hB_card, hIndA, hIndB⟩
  let D₂ := D_all.erase vstar
  have hvstar_ne_r₂ : vstar ≠ r₂ := (Finset.mem_erase.mp hvstar_D).1
  have hvstar_B4 : vstar ∈ B₄' := (Finset.mem_erase.mp hvstar_D).2
  -- Build coalescence tuples `a, tgt : Fin ((s + 1) + (s - 1)) → Fin (4 * s + 7)`:
  let a : Fin ((s + 1) + (s - 1)) → Fin (4 * s + 7) :=
    Fin.addCases (fun i => (eD₁ i).1) (fun j => (eD₂ j).1)
  let tgt : Fin ((s + 1) + (s - 1)) → Fin (4 * s + 7) :=
    Fin.addCases (fun _ => r₁) (fun _ => r₂)
  have hD₂_B4 : ∀ j : Fin (s - 1), (eD₂ j).1 ∈ B₄' := fun j =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ j).2).2).2
  have hD₂_ne_r₂ : ∀ j : Fin (s - 1), (eD₂ j).1 ≠ r₂ := fun j =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ j).2).2).1
  have ha_inj : Function.Injective a := by
    intro i₁ i₂ h
    induction i₁ using Fin.addCases with
    | left x₁ =>
      induction i₂ using Fin.addCases with
      | left x₂ => simp only [a, Fin.addCases_left] at h; exact congrArg (Fin.castAdd (s - 1)) (eD₁.injective (Subtype.ext h))
      | right y₂ =>
        simp only [a, Fin.addCases_left, Fin.addCases_right] at h
        exact absurd (h ▸ hD₂_B4 y₂) (Finset.disjoint_left.mp hB24_disj (Finset.mem_erase.mp (eD₁ x₁).2).2)
    | right y₁ =>
      induction i₂ using Fin.addCases with
      | left x₂ =>
        simp only [a, Fin.addCases_left, Fin.addCases_right] at h
        exact absurd (h ▸ (Finset.mem_erase.mp (eD₁ x₂).2).2) (Finset.disjoint_right.mp hB24_disj (hD₂_B4 y₁))
      | right y₂ => simp only [a, Fin.addCases_right] at h; exact congrArg (Fin.natAdd (s + 1)) (eD₂.injective (Subtype.ext h))
  have hdisj_atgt : ∀ i j, a i ≠ tgt j := by
    intro i j
    induction i using Fin.addCases with
    | left x =>
      induction j using Fin.addCases with
      | left _ => simp only [a, tgt, Fin.addCases_left]; exact (Finset.mem_erase.mp (eD₁ x).2).1
      | right _ =>
        simp only [a, tgt, Fin.addCases_left, Fin.addCases_right]
        exact fun h => Finset.disjoint_left.mp hB24_disj (Finset.mem_erase.mp (eD₁ x).2).2 (h ▸ hr₂)
    | right y =>
      induction j using Fin.addCases with
      | left _ =>
        simp only [a, tgt, Fin.addCases_left, Fin.addCases_right]
        exact fun h => Finset.disjoint_right.mp hB24_disj (hD₂_B4 y) (h ▸ hr₁)
      | right _ => simp only [a, tgt, Fin.addCases_right]; exact hD₂_ne_r₂ y
  -- Define `V_rem` and `R = {v : V_rem // v ≠ r₁' ∧ v ≠ r₂'}` (`|R| = 2s + 5`):
  let V_rem := {v : Fin (4 * s + 7) // ∀ i : Fin ((s + 1) + (s - 1)), v ≠ a i}
  let r₁' : V_rem := ⟨r₁, fun i => by simpa only [tgt, Fin.addCases_left] using (hdisj_atgt i (Fin.castAdd (s - 1) ⟨0, by omega⟩)).symm⟩
  let r₂' : V_rem := ⟨r₂, fun i => by
    induction i using Fin.addCases with
    | left x =>
      simp only [a, Fin.addCases_left]
      exact fun h => Finset.disjoint_right.mp hB24_disj hr₂ (h ▸ (Finset.mem_erase.mp (eD₁ x).2).2)
    | right y => simp only [a, Fin.addCases_right]; exact (hD₂_ne_r₂ y).symm⟩
  have hr₁₂' : r₁' ≠ r₂' := fun h => by
    have hval : r₁ = r₂ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hB24_disj hr₁ (hval ▸ hr₂)
  let R := {v : V_rem // v ≠ r₁' ∧ v ≠ r₂'}
  have hcardR : Fintype.card R = 2 * s + 5 := by
    let S_del : Finset (Fin (4 * s + 7)) := insert r₁ (insert r₂ (Finset.univ.image a))
    have hr₂_not : r₂ ∉ Finset.univ.image a := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; intro i hi; exact r₂'.2 i hi.symm
    have hr₁_not : r₁ ∉ insert r₂ (Finset.univ.image a) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨fun h => hr₁₂' (Subtype.ext h), fun i hi => r₁'.2 i hi.symm⟩
    have hS_card : S_del.card = 2 * s + 2 := by
      rw [Finset.card_insert_of_notMem hr₁_not, Finset.card_insert_of_notMem hr₂_not,
        Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]; omega
    have heq : Fintype.card R = (Finset.univ \ S_del).card := by
      let e : R ≃ {v : Fin (4 * s + 7) // v ∈ Finset.univ \ S_del} :=
        { toFun := fun q => ⟨q.1.1, by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S_del, Finset.mem_insert,
              Finset.mem_image, not_or, not_exists]
            exact ⟨fun h => q.2.1 (Subtype.ext h), fun h => q.2.2 (Subtype.ext h), fun i h => q.1.2 i h.symm⟩⟩
          invFun := fun q => ⟨⟨q.1, fun i h => by
            have hnot := (Finset.mem_sdiff.mp q.2).2
            exact hnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)))⟩,
            fun h => (Finset.mem_sdiff.mp q.2).2 (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))),
            fun h => (Finset.mem_sdiff.mp q.2).2 (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_coe]
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hS_card]; omega
  -- Membership of `B₁ ∪ B₃` and `vstar` inside `R`:
  have hB13_mem : ∀ v ∈ B₁ ∪ B₃, (∀ i : Fin ((s + 1) + (s - 1)), v ≠ a i) ∧ v ≠ r₁ ∧ v ≠ r₂ := by
    intro v hv
    have hdisj2 : v ∉ B₂ := fun h2 => by
      rcases Finset.mem_union.mp hv with h1 | h3
      · exact Finset.disjoint_left.mp hB12_disj h1 h2
      · exact Finset.disjoint_right.mp hB23_disj h3 h2
    have hdisj4 : v ∉ B₄' := fun h4 => by
      rcases Finset.mem_union.mp hv with h1 | h3
      · exact Finset.disjoint_left.mp hB14_disj h1 h4
      · exact Finset.disjoint_left.mp hB34_disj h3 h4
    refine ⟨fun i => ?_, fun h => hdisj2 (h ▸ hr₁), fun h => hdisj4 (h ▸ hr₂)⟩
    induction i using Fin.addCases with
    | left x => simp only [a, Fin.addCases_left]; exact fun h => hdisj2 (h ▸ (Finset.mem_erase.mp (eD₁ x).2).2)
    | right y => simp only [a, Fin.addCases_right]; exact fun h => hdisj4 (h ▸ hD₂_B4 y)
  have hvstar_R_mem : (∀ i : Fin ((s + 1) + (s - 1)), vstar ≠ a i) ∧ vstar ≠ r₁ ∧ vstar ≠ r₂ := by
    refine ⟨fun i => ?_, fun h => Finset.disjoint_right.mp hB24_disj hvstar_B4 (h ▸ hr₁), hvstar_ne_r₂⟩
    induction i using Fin.addCases with
    | left x =>
      simp only [a, Fin.addCases_left]
      exact fun h => Finset.disjoint_right.mp hB24_disj hvstar_B4 (h ▸ (Finset.mem_erase.mp (eD₁ x).2).2)
    | right y => simp only [a, Fin.addCases_right]; exact (Finset.mem_erase.mp (eD₂ y).2).1.symm
  let vstar_R : R := ⟨⟨vstar, hvstar_R_mem.1⟩, fun h => hvstar_R_mem.2.1 (congrArg Subtype.val h),
    fun h => hvstar_R_mem.2.2 (congrArg Subtype.val h)⟩
  -- Define `ind_rem`, `E₁`, `E₂_flat`, `sh₂_flat`:
  let ind_rem : Fin ((s + 1) + (s - 1)) → V_rem → ZMod 2 :=
    fun i q => if q.1 = tgt i then 0 else L.adj q.1 (a i) + L.adj q.1 (tgt i)
  let E₁ : Fin (s + 1) → R → ZMod 2 := fun c q => ind_rem (Fin.castAdd (s - 1) c) q.1
  let E₂_flat : Fin ((s - 1) * 2) → R → ZMod 2 :=
    fun k q => ind_rem (Fin.natAdd (s + 1) (finProdFinEquiv.symm k).1) q.1
  let sh₂_flat : Fin ((s - 1) * 2) → ℕ := fun k => (finProdFinEquiv.symm k).2.1
  have hE₁_eq : ∀ (c : Fin (s + 1)) (q : R), E₁ c q = L.adj q.1.1 (eD₁ c).1 + L.adj q.1.1 r₁ := fun c q => by
    have hqr : q.1.1 ≠ r₁ := fun h => q.2.1 (Subtype.ext h)
    simp only [E₁, ind_rem, tgt, a, Fin.addCases_left, if_neg hqr]
  have hE₂_eq : ∀ (c : Fin (s - 1)) (q : R),
      ind_rem (Fin.natAdd (s + 1) c) q.1 = L.adj q.1.1 (eD₂ c).1 + L.adj q.1.1 r₂ := fun c q => by
    have hqr : q.1.1 ≠ r₂ := fun h => q.2.2 (Subtype.ext h)
    simp only [ind_rem, tgt, a, Fin.addCases_right, if_neg hqr]
  -- Step 2a: `H^{(1)}` non-vanishing via Theorem 1.6 (`B₁` and `B₃` are disjoint `(s + 2)`-bases of `B₂` inside `R`)!
  let B1_R : Finset R := Finset.univ.filter (fun q : R => q.1.1 ∈ B₁)
  let B3_R : Finset R := Finset.univ.filter (fun q : R => q.1.1 ∈ B₃)
  let Bpair : Fin 2 → Finset R := fun m => if m = 0 then B1_R else B3_R
  have hBpair_disj : Pairwise (fun m l : Fin 2 => Disjoint (Bpair m) (Bpair l)) := by
    intro m l hne; fin_cases m <;> fin_cases l
    · exact absurd rfl hne
    · rw [Finset.disjoint_left]; intro q h0 h2
      exact Finset.disjoint_left.mp hB13_disj (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h2).2
    · rw [Finset.disjoint_left]; intro q h2 h0
      exact Finset.disjoint_right.mp hB13_disj (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h0).2
    · exact absurd rfl hne
  have hB1_R_card : B1_R.card = s + 2 := by
    rw [← hB₁_card]
    refine Finset.card_bij (fun q _ => q.1.1) (fun _ hq => (Finset.mem_filter.mp hq).2)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) (fun v hv => ?_)
    have hm := hB13_mem v (Finset.mem_union_left _ hv)
    exact ⟨⟨⟨v, hm.1⟩, fun h => hm.2.1 (congrArg Subtype.val h), fun h => hm.2.2 (congrArg Subtype.val h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hB3_R_card : B3_R.card = s + 2 := by
    rw [← hB₃_card]
    refine Finset.card_bij (fun q _ => q.1.1) (fun _ hq => (Finset.mem_filter.mp hq).2)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) (fun v hv => ?_)
    have hm := hB13_mem v (Finset.mem_union_right _ hv)
    exact ⟨⟨⟨v, hm.1⟩, fun h => hm.2.1 (congrArg Subtype.val h), fun h => hm.2.2 (congrArg Subtype.val h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hBpair_card : ∀ m : Fin 2, (Bpair m).card = (s + 1) + 1 := fun m => by
    fin_cases m
    · simpa [Bpair] using hB1_R_card
    · simpa [Bpair] using hB3_R_card
  have hbasis₁ : ∀ m : Fin 2, AffColIndep (fun c (q : {v : R // v ∈ Bpair m}) => E₁ c q.1) := fun m => by
    fin_cases m
    · have hind := affColIndep_of_gInd_eq_one L B₁ B₂ hB12_disj hB₁_card hB₂_card hB12_g r₁ hr₁ eD₁
      intro c α hrel; refine hind c α fun v => ?_
      have hm := hB13_mem v.1 (Finset.mem_union_left _ v.2)
      let q : R := ⟨⟨v.1, hm.1⟩, fun h => hm.2.1 (congrArg Subtype.val h), fun h => hm.2.2 (congrArg Subtype.val h)⟩
      simpa only [hE₁_eq] using hrel ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
    · have hind := affColIndep_of_gInd_eq_one L B₃ B₂ hB23_disj.symm hB₃_card hB₂_card hB32_g r₁ hr₁ eD₁
      intro c α hrel; refine hind c α fun v => ?_
      have hm := hB13_mem v.1 (Finset.mem_union_right _ v.2)
      let q : R := ⟨⟨v.1, hm.1⟩, fun h => hm.2.1 (congrArg Subtype.val h), fun h => hm.2.2 (congrArg Subtype.val h)⟩
      simpa only [hE₁_eq] using hrel ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
  have hwit₁ := det_HmatSq_ne_zero_of_disjoint_bases (by omega : 1 ≤ s + 1) (by omega : 1 ≤ 2)
    E₁ Bpair hBpair_disj hBpair_card hbasis₁
  -- Step 2b: Prove `Q^{(4)}_{2s + 5}` non-vanishing via Steps 5 → 4 → 3 (packaged as a `Prop`!)
  let L_R := inducedTournament (inducedTournament L (fun v => ∀ i : Fin ((s + 1) + (s - 1)), v ≠ a i))
    (fun v => v ≠ r₁' ∧ v ≠ r₂')
  have hQ4_wit : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (wR_Q4 : R → K),
      Function.Injective wR_Q4 ∧
      (codimBdyMat L_R wR_Q4 (fun q => L.adj q.1.1 r₂) (2 * s + 1) ((s - 1) * 2) E₂_flat sh₂_flat).det ≠ 0 := by
    let R' := {q : R // q ≠ vstar_R}
    have hcardR' : Fintype.card R' = (2 * s + 1) + 3 := by
      have h1 : Fintype.card R' = (Finset.univ.erase vstar_R).card := by
        rw [Fintype.card_subtype]; congr 1; ext q; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardR]; omega
    -- `u` belongs to `R'`:
    have hu_R_mem := hB13_mem u hu_13
    have hu_ne_vstar : u ≠ vstar := fun h => by
      rcases Finset.mem_union.mp hu_13 with h1 | h3
      · exact Finset.disjoint_left.mp hB14_disj h1 (h ▸ hvstar_B4)
      · exact Finset.disjoint_left.mp hB34_disj h3 (h ▸ hvstar_B4)
    let u_R' : R' := ⟨⟨⟨u, hu_R_mem.1⟩, fun h => hu_R_mem.2.1 (congrArg Subtype.val h),
        fun h => hu_R_mem.2.2 (congrArg Subtype.val h)⟩,
      fun h => hu_ne_vstar (congrArg (fun z : R => z.1.1) h)⟩
    let R'' := {q : R' // q ≠ u_R'}
    have hcardR'' : Fintype.card R'' = 2 * s + 3 := by
      have h1 : Fintype.card R'' = (Finset.univ.erase u_R').card := by
        rw [Fintype.card_subtype]; congr 1; ext q; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardR']; omega
    -- Every `q ∈ R''` lies in `A ⊔ B`!
    have hR''_AB : ∀ q : R'', q.1.1.1.1 ∈ A ∨ q.1.1.1.1 ∈ B := fun q => by
      have hne_u : q.1.1.1.1 ≠ u := fun h => q.2 (Subtype.ext (Subtype.ext (Subtype.ext h)))
      have hmem_13 : q.1.1.1.1 ∈ B₁ ∪ B₃ := by
        let x := q.1.1.1.1
        rcases hcover x with h0 | h1 | h2 | h3
        · exact Finset.mem_union_left _ h0
        · exfalso
          by_cases hr : x = r₁
          · exact q.1.1.2.1 (Subtype.ext hr)
          · exact q.1.1.1.2 (Fin.castAdd (s - 1) (eD₁.symm ⟨x, Finset.mem_erase.mpr ⟨hr, h1⟩⟩)) (by simp [a, x])
        · exact Finset.mem_union_right _ h2
        · exfalso
          by_cases hr : x = r₂
          · exact q.1.1.2.2 (Subtype.ext hr)
          · by_cases hv : x = vstar
            · exact q.1.2 (Subtype.ext (Subtype.ext hv))
            · exact q.1.1.1.2 (Fin.natAdd (s + 1) (eD₂.symm ⟨x, Finset.mem_erase.mpr ⟨hv, Finset.mem_erase.mpr ⟨hr, h3⟩⟩⟩)) (by simp [a, x])
      have hmem_er : q.1.1.1.1 ∈ A ∪ B := by rw [hAB_union]; exact Finset.mem_erase.mpr ⟨hne_u, hmem_13⟩
      exact Finset.mem_union.mp hmem_er
    -- Partition `R''` by `PA q := q.1.1.1.1 ∈ A` (`A_sub ≃ A`, `B_sub ≃ B`, sizes `s + 2` and `s + 1`):
    let PA : R'' → Prop := fun q => q.1.1.1.1 ∈ A
    let A_sub := {q : R'' // PA q}
    let B_sub := {q : R'' // ¬ PA q}
    have hA_to_13 : ∀ v ∈ A, v ∈ B₁ ∪ B₃ ∧ v ≠ u := fun v hv => by
      have hm : v ∈ (B₁ ∪ B₃).erase u := hAB_union ▸ Finset.mem_union_left _ hv
      exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
    have hB_to_13 : ∀ v ∈ B, v ∈ B₁ ∪ B₃ ∧ v ≠ u := fun v hv => by
      have hm : v ∈ (B₁ ∪ B₃).erase u := hAB_union ▸ Finset.mem_union_right _ hv
      exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
    let hA_sub_eq : A_sub ≃ {v : Fin (4 * s + 7) // v ∈ A} :=
      { toFun := fun x => ⟨x.1.1.1.1.1, x.2⟩
        invFun := fun v =>
          have h13 := hA_to_13 v.1 v.2
          have hm := hB13_mem v.1 h13.1
          have hvne : v.1 ≠ vstar := fun h => by
            rcases Finset.mem_union.mp h13.1 with h1 | h3
            · exact Finset.disjoint_left.mp hB14_disj h1 (h ▸ hvstar_B4)
            · exact Finset.disjoint_left.mp hB34_disj h3 (h ▸ hvstar_B4)
          ⟨⟨⟨⟨⟨v.1, hm.1⟩, fun h => hm.2.1 (congrArg Subtype.val h), fun h => hm.2.2 (congrArg Subtype.val h)⟩,
            fun h => hvne (congrArg (fun z : R => z.1.1) h)⟩,
            fun h => h13.2 (congrArg (fun z : R' => z.1.1.1) h)⟩, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let hB_sub_eq : B_sub ≃ {v : Fin (4 * s + 7) // v ∈ B} :=
      { toFun := fun y => ⟨y.1.1.1.1.1, (hR''_AB y.1).resolve_left y.2⟩
        invFun := fun v =>
          have h13 := hB_to_13 v.1 v.2
          have hm := hB13_mem v.1 h13.1
          have hvne : v.1 ≠ vstar := fun h => by
            rcases Finset.mem_union.mp h13.1 with h1 | h3
            · exact Finset.disjoint_left.mp hB14_disj h1 (h ▸ hvstar_B4)
            · exact Finset.disjoint_left.mp hB34_disj h3 (h ▸ hvstar_B4)
          have hnotA : v.1 ∉ A := Finset.disjoint_right.mp hAB_disj v.2
          ⟨⟨⟨⟨⟨v.1, hm.1⟩, fun h => hm.2.1 (congrArg Subtype.val h), fun h => hm.2.2 (congrArg Subtype.val h)⟩,
            fun h => hvne (congrArg (fun z : R => z.1.1) h)⟩,
            fun h => h13.2 (congrArg (fun z : R' => z.1.1.1) h)⟩, hnotA⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hA_sub_card : Fintype.card A_sub = (s + 1) + 1 := by rw [Fintype.card_congr hA_sub_eq, Fintype.card_coe, hA_card]
    have hB_sub_card : Fintype.card B_sub = s + 1 := by rw [Fintype.card_congr hB_sub_eq, Fintype.card_coe, hB_card]
    -- Columns for `splitHankelMat` on `R''` (`n₀ = s + 1`, `n₁ = s - 1`):
    -- `C₀`: first `s - 1` cols `T_{D₂}`, col `s - 1` is `T_{vstar}`, col `s` is `L_{·, u} + L_{·, r₂}`!
    -- `C₁`: `s - 1` cols `T_{D₂}`!
    let eD_all' : Fin s ≃ {v : Fin (4 * s + 7) // v ∈ D_all} :=
      { toFun := fun i => if h : i.1 < s - 1 then ⟨(eD₂ ⟨i.1, h⟩).1, (Finset.mem_erase.mp (eD₂ _).2).2⟩ else ⟨vstar, hvstar_D⟩
        invFun := fun v => if h : v.1 = vstar then ⟨s - 1, by omega⟩ else ⟨(eD₂.symm ⟨v.1, Finset.mem_erase.mpr ⟨h, v.2⟩⟩).1, by omega⟩
        left_inv := fun i => by
          by_cases h : i.1 < s - 1
          · have hne : (eD₂ ⟨i.1, h⟩).1 ≠ vstar := (Finset.mem_erase.mp (eD₂ _).2).1
            simp [h, hne]
          · have hi : i.1 = s - 1 := by have := i.2; omega
            simp [h]; exact Fin.ext hi.symm
        right_inv := fun v => by
          by_cases h : v.1 = vstar
          · simp [h]; exact Subtype.ext h.symm
          · simp [h, (eD₂.symm ⟨v.1, Finset.mem_erase.mpr ⟨h, v.2⟩⟩).2] }
    let C₀ : Fin (s + 1) → R'' → ZMod 2 := fun i q =>
      Fin.lastCases (L.adj q.1.1.1.1 u + L.adj q.1.1.1.1 r₂)
        (fun j => L.adj q.1.1.1.1 (eD_all' j).1 + L.adj q.1.1.1.1 r₂) i
    let C₁ : Fin (s - 1) → R'' → ZMod 2 := fun j q => L.adj q.1.1.1.1 (eD₂ j).1 + L.adj q.1.1.1.1 r₂
    -- `AffColIndep` for `C₀` on `A_sub` (permutation of `hIndA`) and `C₁` on `B_sub` (`hIndB`):
    have hC0_indep : AffColIndep (fun i (x : A_sub) => C₀ i x.1) := by
      let σ : Fin s ≃ Fin s := eD_all'.trans eD_all.symm
      intro c α hrel
      let c' : Fin (s + 1) → ZMod 2 := Fin.lastCases (c (Fin.last s)) (fun j => c (σ.symm j).castSucc)
      have hrel' : ∀ v : {v : Fin (4 * s + 7) // v ∈ A},
          (∑ i : Fin (s + 1), c' i * Fin.lastCases (L.adj v.1 u + L.adj v.1 r₂)
            (fun j => L.adj v.1 (eD_all j).1 + L.adj v.1 r₂) i) + α = 0 := fun v => by
        have hrv := hrel (hA_sub_eq.symm v)
        simp only [C₀, hA_sub_eq, Equiv.coe_fn_symm_mk] at hrv
        rw [Fin.sum_univ_castSucc] at hrv ⊢
        simp only [c', Fin.lastCases_last, Fin.lastCases_castSucc] at hrv ⊢
        have hsum : (∑ j : Fin s, c (σ.symm j).castSucc * (L.adj v.1 (eD_all j).1 + L.adj v.1 r₂)) =
            ∑ j : Fin s, c j.castSucc * (L.adj v.1 (eD_all' j).1 + L.adj v.1 r₂) := by
          rw [← Equiv.sum_comp σ]
          refine Finset.sum_congr rfl fun j _ => by
            rw [Equiv.symm_apply_apply]; simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]
        rw [hsum]; exact hrv
      rcases hIndA c' α hrel' with ⟨hc'0, hα0⟩
      refine ⟨fun i => Fin.lastCases (by simpa [c'] using hc'0 (Fin.last s))
        (fun j => by simpa [c'] using hc'0 (σ j).castSucc) i, hα0⟩
    have hC1_indep : AffColIndep (fun j (y : B_sub) => C₁ j y.1) := fun c α hrel =>
      hIndB c α fun v => by simpa only [C₁, hB_sub_eq, Equiv.coe_fn_symm_mk] using hrel (hB_sub_eq.symm v)
    -- Apply `conjd_4s_plus_7_q4_witness` (over abstract `R`, zero nested-subtype `whnf`!)
    let u_R : R := ⟨⟨u, hu_R_mem.1⟩, fun h => hu_R_mem.2.1 (congrArg Subtype.val h),
        fun h => hu_R_mem.2.2 (congrArg Subtype.val h)⟩
    have hu_R_ne : u_R ≠ vstar_R := fun h => hu_ne_vstar (congrArg (fun z : R => z.1.1) h)
    have hC0_indep' : AffColIndep (fun (i : Fin (s + 1)) (x : {q // PA q}) =>
        Fin.lastCases (L_R.adj x.1.1.1 u_R + L.adj x.1.1.1.1.1 r₂)
          (fun j : Fin s => if h : j.1 < s - 1 then L.adj x.1.1.1.1.1 (eD₂ ⟨j.1, h⟩).1 + L.adj x.1.1.1.1.1 r₂
            else L_R.adj x.1.1.1 vstar_R + L.adj x.1.1.1.1.1 r₂) i) := by
      have hfun : (fun (i : Fin (s + 1)) (x : {q // PA q}) =>
          Fin.lastCases (L_R.adj x.1.1.1 u_R + L.adj x.1.1.1.1.1 r₂)
            (fun j : Fin s => if h : j.1 < s - 1 then L.adj x.1.1.1.1.1 (eD₂ ⟨j.1, h⟩).1 + L.adj x.1.1.1.1.1 r₂
              else L_R.adj x.1.1.1 vstar_R + L.adj x.1.1.1.1.1 r₂) i) =
          (fun i (x : A_sub) => C₀ i x.1) := by
        funext i x
        refine Fin.lastCases (by simp [C₀, L_R, inducedTournament, u_R]) (fun j => ?_) i
        simp only [C₀, Fin.lastCases_castSucc, eD_all', Equiv.coe_fn_mk, L_R, inducedTournament, vstar_R]
        split_ifs <;> rfl
      rw [hfun]; exact hC0_indep
    rcases conjd_4s_plus_7_q4_witness hs L_R hcardR vstar_R u_R hu_R_ne
      (fun q => L.adj q.1.1 r₂) (fun j q => L.adj q.1.1 (eD₂ j).1 + L.adj q.1.1 r₂)
      PA hA_sub_card hB_sub_card hC0_indep' hC1_indep with ⟨K, _, _, wR_Q4, hwR_Q4, hQ4_det⟩
    refine ⟨K, inferInstance, inferInstance, wR_Q4, hwR_Q4, ?_⟩
    have hE2_fun : (fun k q => L.adj q.1.1 (eD₂ (finProdFinEquiv.symm k).1).1 + L.adj q.1.1 r₂) = E₂_flat := by
      funext k q; exact (hE₂_eq (finProdFinEquiv.symm k).1 q).symm
    rw [← hE2_fun]; exact hQ4_det
  -- Step 2c: Embed BOTH `H^{(1)}` AND `Q^{(4)}_{2s + 5}` into ONE shared `GenField (2s + 7) (ZMod 2)`!
  let Ntot := 2 * s + 7
  let _ : CharP (GenField Ntot (ZMod 2)) 2 := charP_genField_zmod2 Ntot
  let eR : R ≃ Fin (2 * s + 5) := (Fintype.equivFin R).trans (finCongr hcardR)
  let ιR : R ↪ Fin Ntot :=
    ⟨fun q => ⟨(eR q).1, by omega⟩, fun q₁ q₂ h => eR.injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  let w0G : R → GenField Ntot (ZMod 2) := fun q => genNodes Ntot (ZMod 2) (ιR q)
  have hw0G : Function.Injective w0G := (genNodes_injective Ntot (ZMod 2)).comp ιR.injective
  let α₁ : GenField Ntot (ZMod 2) := genNodes Ntot (ZMod 2) ⟨2 * s + 5, by omega⟩
  let α₂ : GenField Ntot (ZMod 2) := genNodes Ntot (ZMod 2) ⟨2 * s + 6, by omega⟩
  have hα₁_ne : α₁ ≠ 0 := genNodes_zmod2_ne_zero Ntot ⟨2 * s + 5, by omega⟩
  have hα₂_ne : α₂ ≠ 0 := genNodes_zmod2_ne_zero Ntot ⟨2 * s + 6, by omega⟩
  have hα₁₂_ne : α₁ ≠ α₂ := fun h => by
    have := congrArg Fin.val (genNodes_injective Ntot (ZMod 2) h); simp at this
  have hH₁G : (HmatSq w0G 2 E₁).det ≠ 0 := by
    have h := @HmatSq_embed_genField R _ _ (s + 1) 2 E₁ hwit₁ Ntot ιR
    have hfun : (fun q : R => genNodes Ntot (ZMod 2) (ιR q)) = w0G := rfl
    rw [hfun] at h; exact h
  have hQ4G : (codimBdyMat L_R w0G (fun q => L.adj q.1.1 r₂) (2 * s + 1) ((s - 1) * 2) E₂_flat sh₂_flat).det ≠ 0 := by
    have h := codimBdyMat_embed_genField L_R (fun q => L.adj q.1.1 r₂) E₂_flat sh₂_flat hQ4_wit ιR
    have hfun : (genNodes Ntot (ZMod 2) ∘ ιR) = w0G := rfl
    rw [hfun] at h; exact h
  -- Step 2d: Apply `two_target_split_box_limit_asym` → `genBordered_multi_coalesce` → `biform_nondeg_of_b3_det_ne_zero`!
  let delta_rem : Fin ((s + 1) + (s - 1)) → Fin ((s + 1) + (s - 1)) → ZMod 2 :=
    fun i₁ i₂ => if tgt i₁ = tgt i₂ then 0 else
      L.adj (a i₁) (a i₂) + L.adj (a i₁) (tgt i₂) + L.adj (tgt i₁) (a i₂) + L.adj (tgt i₁) (tgt i₂)
  have hsplit := @two_target_split_box_limit_asym V_rem (GenField Ntot (ZMod 2)) _ _ inferInstance
    (charP_genField_zmod2 Ntot) (inducedTournament L (fun v => ∀ i : Fin ((s + 1) + (s - 1)), v ≠ a i))
    s (s - 1) r₁' r₂' hr₁₂' hcardR ind_rem
    (fun c => by simp only [ind_rem, tgt, r₁', Fin.addCases_left, ↓reduceIte])
    (fun c => by simp only [ind_rem, tgt, r₂', Fin.addCases_right, ↓reduceIte])
    delta_rem w0G hw0G α₁ α₂ hα₁_ne hα₂_ne hα₁₂_ne hH₁G hQ4G
  rcases hsplit with ⟨w1, hw1, hdet1⟩
  have hanc_eq : (Fin.addCases (fun _ => r₁') (fun _ => r₂') : Fin ((s + 1) + (s - 1)) → V_rem) =
      fun i => ⟨tgt i, fun j => (hdisj_atgt j i).symm⟩ := by
    funext i
    induction i using Fin.addCases with
    | left c => apply Subtype.ext; simp only [tgt, r₁', Fin.addCases_left]
    | right c => apply Subtype.ext; simp only [tgt, r₂', Fin.addCases_right]
  rw [hanc_eq] at hdet1
  have hmulti := genBordered_multi_coalesce L (2 * s + 1) 2 ((s + 1) + (s - 1)) a tgt ha_inj hdisj_atgt
    ⟨RatFunc (GenField Ntot (ZMod 2)), inferInstance, inferInstance, w1, hw1, hdet1⟩
  rcases hmulti with ⟨K2, _, _, w2, hw2, hdet2⟩
  have hd_eq : (2 * s + 1) + ((s + 1) + (s - 1)) = 4 * s + 2 - 1 := by omega
  rw [hd_eq, genBorderedMat_k0_det_eq_b3Mat] at hdet2
  have hb3 := (b3_gen_and_rat_of_char2_witness L ⟨K2, inferInstance, inferInstance, w2, hw2, hdet2⟩).1
  exact biform_nondeg_of_b3_det_ne_zero (by omega) (by omega) (by omega) L hb3

end Theorem123

end Harborth.Paper2
