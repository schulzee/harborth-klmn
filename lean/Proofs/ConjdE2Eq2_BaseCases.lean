/-
Paper 2 — Reversal Duality & Base Cases `N = 5, 6, 7` for Grand-Slam Theorem 1.25
(`ConjdE2Eq2_BaseCases.lean`)

Formalizes (100% pure math, zero `sorry`, zero `native_decide`, zero custom axioms):
  - **Section 1 (Exact `(e₁, e₂) ↔ (e₂, e₁)` Reversal Duality):**
    - `reverseTournament L` & `biformMat_swap_reverse`: over ANY field `K`,
      `biformMat L w e₁ e₂` is non-degenerate iff `biformMat (reverseTournament L) w e₂ e₁` is!
  - **Section 2 (Base Cases `e₂ = 0` for ALL `N ≥ 3`, `N = 5 (0, 2)`, & `N = 6 (1, 2)`):**
    - `conjd_e2_eq_0`: Conjecture D at `(N - 3, 0)` for ALL `N ≥ 3` over BOTH `𝔽₂(w)` & `ℚ(w)`.
    - `conjd_n5_02`: `N = 5, (0, 2)` over BOTH `𝔽₂(w)` & `ℚ(w)`.
    - `conjd_n6_12`: `N = 6, (1, 2)` over BOTH `𝔽₂(w)` & `ℚ(w)`.
  - **Section 3 (Pure-Math Proof of `N = 7, (2, 2)` over BOTH `𝔽₂(w)` & `ℚ(w)`):**
    - `M4_n7`: the 4×4 system `B_{7, L}(g_r, (X + Y) h_c)` for `g ∈ {1, Y, Y², XY²}`, `h ∈ {1, Y, X, XY}`.
    - `biform_n7_22_of_M4_det_ne_zero` + `M4_n7_genField_of_char2_witness`.
    - `exists_pair_23_n7` (Seidel-invariant `(2, 3)`-disagreement pair in every 7-tournament).
    - `exists_nonconst_pair_n5` (4-line XOR identity on every 5-tournament).
    - `det_H2_ne_zero_n5`, `det_T2_ne_zero_n5`, and **`theorem conjd_n7_22`**!
-/

import ConjdE2Eq2_4s7_4s8

open scoped BigOperators Matrix
open Polynomial

namespace Harborth.Paper2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Section 1: Exact Reversal Duality `(e₁, e₂) ↔ (e₂, e₁)` -/

section ReversalDuality

/-- The reversed tournament `L^rev` with `L^rev.adj p q := L.adj q p`. -/
def reverseTournament {V : Type*} (L : Tournament V) : Tournament V where
  adj p q := L.adj q p
  irrefl p := L.irrefl p
  complete p q h := by rw [add_comm]; exact L.complete p q h

/-- Exact matrix duality over ANY field `K`:
`biformMat L w e₁ e₂ = (-1 : K) • (biformMat (reverseTournament L) w e₂ e₁).reindex Prod.swap Prod.swap`! -/
lemma biformMat_eq_neg_reindex_reverse {N : ℕ} {K : Type*} [Field K]
    (L : Tournament (Fin N)) (w : Fin N → K) (e₁ e₂ : ℕ) :
    biformMat L w e₁ e₂ =
      (-1 : K) • (biformMat (reverseTournament L) w e₂ e₁).reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [biformMat, reverseTournament, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.of_apply,
    neg_one_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- Exact non-degeneracy equivalence `(e₁, e₂) ↔ (e₂, e₁)` via tournament reversal over ANY field `K`. -/
theorem biformMat_det_ne_zero_iff_reverse {N : ℕ} {K : Type*} [Field K]
    (L : Tournament (Fin N)) (w : Fin N → K) (e₁ e₂ : ℕ) :
    (biformMat L w e₁ e₂).det ≠ 0 ↔ (biformMat (reverseTournament L) w e₂ e₁).det ≠ 0 := by
  rw [biformMat_eq_neg_reindex_reverse, Matrix.det_smul, Matrix.det_reindex_self]
  constructor
  · intro h; exact right_ne_zero_of_mul h
  · intro h; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

end ReversalDuality

/-! ### Section 2: Base Cases `e₂ = 0` (ALL `N ≥ 3`), `N = 5 (0, 2)`, & `N = 6 (1, 2)` -/

section SmallBaseCases

/-- **Char-2 → `ℚ` Lift for `biformMat`:**
For any `N, e₁, e₂` and any tournament `L` on `Fin N`, non-degeneracy of `biformMat L (genNodes N (ZMod 2)) e₁ e₂`
automatically implies non-degeneracy of `biformMat L (genNodes N ℚ) e₁ e₂` over `ℚ(w₁, ..., w_N)`! -/
theorem biform_rat_of_char2_det_ne_zero {N e₁ e₂ : ℕ} (L : Tournament (Fin N))
    (hdet2 : (biformMat L (genNodes N (ZMod 2)) e₁ e₂).det ≠ 0) :
    (biformMat L (genNodes N ℚ) e₁ e₂).det ≠ 0 := by
  have hZ_poly : (biformPolyMat ℤ L e₁ e₂).det ≠ 0 := by
    intro h0
    have hmap2 := congrArg (MvPolynomial.map (Int.castRingHom (ZMod 2))) h0
    rw [map_zero, ← map_det_eq] at hmap2
    have hmod2 : (biformPolyMat ℤ L e₁ e₂).map (MvPolynomial.map (Int.castRingHom (ZMod 2))) = biformPolyMat (ZMod 2) L e₁ e₂ := by
      ext ab ab'
      simp only [Matrix.map_apply, biformPolyMat, Matrix.of_apply, map_sum, map_mul, map_sub, map_pow,
        MvPolynomial.map_X, MvPolynomial.map_C, tourEntry_map, map_deltaComplPoly]
    rw [hmod2] at hmap2
    have halg := congrArg (algebraMap (MvPolynomial (Fin N) (ZMod 2)) (GenField N (ZMod 2))) hmap2
    rw [map_zero, ← map_det_eq, ← eval₂_genNodes_eq_algebraMap (ZMod 2)] at halg
    have hev := biformPolyMat_eval₂ (genBaseHom N (ZMod 2)) L (genNodes_injective N (ZMod 2)) e₁ e₂
    rw [hev, Matrix.det_smul] at halg
    have hprod_ne : MvPolynomial.eval₂ (genBaseHom N (ZMod 2)) (genNodes N (ZMod 2)) (deltaAllPoly N (ZMod 2)) ≠ 0 := by
      unfold deltaAllPoly deltaPoly
      simp only [MvPolynomial.eval₂_prod, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]
      exact Finset.prod_ne_zero_iff.mpr fun p _ => Finset.prod_ne_zero_iff.mpr fun r hr =>
        sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (genNodes_injective N (ZMod 2) h.symm)
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hprod_ne)) hdet2 halg
  have hQ_poly : (algebraMap (MvPolynomial (Fin N) ℚ) (GenField N ℚ)) ((biformPolyMat ℚ L e₁ e₂).det) ≠ 0 := by
    intro h0
    have hQ0 : (biformPolyMat ℚ L e₁ e₂).det = 0 :=
      IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
    have hmapQ : (biformPolyMat ℤ L e₁ e₂).map (MvPolynomial.map (Int.castRingHom ℚ)) = biformPolyMat ℚ L e₁ e₂ := by
      ext ab ab'
      simp only [Matrix.map_apply, biformPolyMat, Matrix.of_apply, map_sum, map_mul, map_sub, map_pow,
        MvPolynomial.map_X, MvPolynomial.map_C, tourEntry_map, map_deltaComplPoly]
    rw [← hmapQ, map_det_eq] at hQ0
    exact hZ_poly (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (hQ0.trans (map_zero _).symm))
  have hmap := congrArg Matrix.det
    (biformPolyMat_eval₂ (genBaseHom N ℚ) L (genNodes_injective N ℚ) e₁ e₂)
  rw [eval₂_genNodes_eq_algebraMap ℚ, map_det_eq, Matrix.det_smul] at hmap
  intro h0
  rw [h0, mul_zero] at hmap
  exact hQ_poly hmap

/-- **Conjecture D at `e₂ = 0` (ALL `N ≥ 3`):**
For EVERY `N ≥ 3` and EVERY `N`-tournament `L`, `B_{N, L}` on `P_{N - 3, 0}` is non-degenerate
over BOTH `𝔽₂(w₁, ..., w_N)` AND `ℚ(w₁, ..., w_N)`! -/
theorem conjd_e2_eq_0 {N : ℕ} (hN : 3 ≤ N) (L : Tournament (Fin N)) :
    (biformMat L (genNodes N (ZMod 2)) (N - 3) 0).det ≠ 0 ∧
    (biformMat L (genNodes N ℚ) (N - 3) 0).det ≠ 0 := by
  have hdet2 : (biformMat L (genNodes N (ZMod 2)) (N - 3) 0).det ≠ 0 := by
    by_contra hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨f, hfne, hf0⟩
    have hdiag := biform_diag_zero_of_ker (by omega : (N - 3) + 0 + 3 = N) L f hf0
    have hf_eq0 := (bivar_factor_diag (by omega : (N - 3) + 0 < N) (genNodes_injective N (ZMod 2)) f hdiag).1 rfl
    exact hfne hf_eq0
  exact ⟨hdet2, biform_rat_of_char2_det_ne_zero L hdet2⟩

/-- **Base Case `N = 5, (0, 2)`:** immediate from `conjd_e2_eq_0` at `N = 5` and reversal duality! -/
theorem conjd_n5_02 (L : Tournament (Fin 5)) :
    (biformMat L (genNodes 5 (ZMod 2)) 0 2).det ≠ 0 ∧
    (biformMat L (genNodes 5 ℚ) 0 2).det ≠ 0 := by
  have h := conjd_e2_eq_0 (by omega : 3 ≤ 5) (reverseTournament L)
  exact ⟨(biformMat_det_ne_zero_iff_reverse L _ 0 2).mpr h.1,
         (biformMat_det_ne_zero_iff_reverse L _ 0 2).mpr h.2⟩

/-- **Base Case `N = 6, (1, 2)`:** immediate from Theorem 1.3 (`conjd_e2_eq_1_even`, `t = 1`) and reversal duality! -/
theorem conjd_n6_12 (L : Tournament (Fin 6)) :
    (biformMat L (genNodes 6 (ZMod 2)) 1 2).det ≠ 0 ∧
    (biformMat L (genNodes 6 ℚ) 1 2).det ≠ 0 := by
  have h := conjd_e2_eq_1_even (by omega : 1 ≤ 1) (reverseTournament L)
  exact ⟨(biformMat_det_ne_zero_iff_reverse L _ 1 2).mpr h.1,
         (biformMat_det_ne_zero_iff_reverse L _ 1 2).mpr h.2⟩

end SmallBaseCases

/-! ### Section 3: Pure-Math Proof of `N = 7, (2, 2)` over BOTH `𝔽₂(w)` AND `ℚ(w)` -/

section CaseN7

/-- Row exponents `g_r ∈ {(0, 0), (0, 1), (0, 2), (1, 2)}` of the `4 × 4` system `M4_n7`. -/
def n7RowExp : Fin 4 → Fin 3 × Fin 3
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 2)

/-- Column exponents `h_c ∈ {(0, 0), (0, 1), (1, 0), (1, 1)}` of the `4 × 4` system `M4_n7`. -/
def n7ColExp : Fin 4 → Fin 2 × Fin 2
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | 3 => (1, 1)

/-- The `4 × 4` test matrix `M4_n7(L, w)` with `(r, c)` entry `B_{7, L}(g_r, (X + Y) h_c)` in char 2. -/
noncomputable def M4_n7 {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (L : Tournament V) (w : V → K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun r c =>
    let ab := n7RowExp r
    let cd := n7ColExp c
    ∑ p : V, ∑ q : V,
      tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 2 *
        w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1)

/-- **Bridge Lemma (`biform_n7_22_of_M4_det_ne_zero`):**
If `det (M4_n7 L (genNodes 7 (ZMod 2))) ≠ 0`, then `B_{7, L}` on `P_{2, 2}` is non-degenerate
over BOTH `𝔽₂(w₁, ..., w₇)` AND `ℚ(w₁, ..., w₇)`! -/
theorem biform_n7_22_of_M4_det_ne_zero (L : Tournament (Fin 7))
    (hM4 : (M4_n7 L (genNodes 7 (ZMod 2))).det ≠ 0) :
    (biformMat L (genNodes 7 (ZMod 2)) 2 2).det ≠ 0 ∧
    (biformMat L (genNodes 7 ℚ) 2 2).det ≠ 0 := by
  let K := GenField 7 (ZMod 2)
  let _ : CharP K 2 := charP_genField_zmod2 7
  let w := genNodes 7 (ZMod 2)
  have hw : Function.Injective w := genNodes_injective 7 (ZMod 2)
  have hdet2 : (biformMat L w 2 2).det ≠ 0 := by
    by_contra hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨f, hfne, hf0⟩
    have hdiag := biform_diag_zero_of_ker (by omega : 2 + 2 + 3 = 7) L f hf0
    rcases (bivar_factor_diag (by omega : 2 + 2 < 7) hw f hdiag).2 (by omega) (by omega) with ⟨h, hfac, hh0⟩
    let hvec : Fin 4 → K := fun c => h (n7ColExp c)
    have hvec_ne : hvec ≠ 0 := fun h0 => hfne (hh0 (by
      funext ⟨c, d⟩
      fin_cases c <;> fin_cases d
      · exact congrFun h0 0
      · exact congrFun h0 1
      · exact congrFun h0 2
      · exact congrFun h0 3))
    have hM4_zero : (M4_n7 L w).mulVec hvec = 0 := by
      funext r
      have hdot0 : dotProduct (Pi.single (n7RowExp r) (1 : K)) ((biformMat L w 2 2).mulVec f) = 0 := by
        rw [hf0, dotProduct_zero]
      rw [biformMat_quad] at hdot0
      have hsingle : ∀ x y : K, evalBivar (Pi.single (n7RowExp r) (1 : K)) x y =
          x ^ (n7RowExp r).1.1 * y ^ (n7RowExp r).2.1 := fun x y => by
        unfold evalBivar
        rw [Finset.sum_eq_single (n7RowExp r)]
        · simp
        · intro ab _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum_h : ∀ x y : K, (∑ ab : Fin 2 × Fin 2, h ab * x ^ ab.1.1 * y ^ ab.2.1) =
          ∑ c : Fin 4, hvec c * x ^ (n7ColExp c).1.1 * y ^ (n7ColExp c).2.1 := fun x y => by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_four]
        simp [hvec, n7ColExp]; ring
      have heq : (M4_n7 L w).mulVec hvec r =
          ∑ p : Fin 7, ∑ q : Fin 7,
            tourEntry (K := K) (L.adj p q) * Harborth.Paper1.lagrangeWeight w p *
              Harborth.Paper1.lagrangeWeight w q * (w p - w q) *
              evalBivar (Pi.single (n7RowExp r) (1 : K)) (w p) (w q) * evalBivar f (w q) (w p) := by
        simp only [Matrix.mulVec, dotProduct, M4_n7, Matrix.of_apply, hsingle, hfac, hsum_h, lagWt_eq_lagrangeWeight]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [char2_sub_eq_add (w p) (w q), char2_sub_eq_add (w q) (w p), add_comm (w q) (w p), sq, pow_add, pow_add]
        ring
      rw [heq]; exact hdot0
    exact hM4 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨hvec, hvec_ne, hM4_zero⟩)
  exact ⟨hdet2, biform_rat_of_char2_det_ne_zero L hdet2⟩

/-- **GenField Bridge for `M4_n7`:** any char-2 witness `w₀ : Fin 7 → K₀` with `det (M4_n7 L w₀) ≠ 0`
immediately lifts to `det (M4_n7 L (genNodes 7 (ZMod 2))) ≠ 0`! -/
lemma M4_n7_genField_of_char2_witness (L : Tournament (Fin 7))
    (hwit : ∃ (K₀ : Type) (_ : Field K₀) (_ : CharP K₀ 2) (w₀ : Fin 7 → K₀),
      Function.Injective w₀ ∧ (M4_n7 L w₀).det ≠ 0) :
    (M4_n7 L (genNodes 7 (ZMod 2))).det ≠ 0 := by
  let P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 7) (ZMod 2)) :=
    Matrix.of fun r c =>
      let ab := n7RowExp r
      let cd := n7ColExp c
      ∑ p : Fin 7, ∑ q : Fin 7,
        MvPolynomial.C (L.adj p q) * deltaComplPoly 7 (ZMod 2) p * deltaComplPoly 7 (ZMod 2) q *
          (MvPolynomial.X p + MvPolynomial.X q) ^ 2 *
          MvPolynomial.X p ^ (ab.1.1 + cd.2.1) * MvPolynomial.X q ^ (ab.2.1 + cd.1.1)
  have heval : ∀ (K : Type) [Field K] [CharP K 2] (w : Fin 7 → K), Function.Injective w →
      ∃ c : K, c ≠ 0 ∧ P.map (MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) K) w) = c • M4_n7 L w := by
    intro K _ _ w hw
    let D : K := MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) K) w (deltaAllPoly 7 (ZMod 2))
    have hD_ne : D ≠ 0 := by
      dsimp only [D, deltaAllPoly, deltaPoly]
      simp only [MvPolynomial.eval₂_prod, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]
      exact Finset.prod_ne_zero_iff.mpr fun p _ => Finset.prod_ne_zero_iff.mpr fun r hr =>
        sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (hw h.symm)
    refine ⟨D ^ 2, pow_ne_zero 2 hD_ne, ?_⟩
    ext r c
    simp only [P, M4_n7, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, eval₂_deltaCompl_eq (ZMod.castHom (dvd_refl 2) K) hw]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    have hcast : ZMod.castHom (dvd_refl 2) K (L.adj p q) = tourEntry (K := K) (L.adj p q) := by
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz2 (L.adj p q) with h | h <;> simp [h, tourEntry]
    rw [hcast, ← lagWt_eq_lagrangeWeight, ← lagWt_eq_lagrangeWeight]; dsimp only [D]; ring
  have hres := genField_det_ne_zero_of_char2_witness P (fun K _ _ w => M4_n7 L w) heval hwit (Function.Embedding.refl (Fin 7))
  simpa [Function.comp_def] using hres

/-- **7-Tournament `(2, 3)`-Disagreement Pair Lemma (`exists_pair_23_n7`):**
Every tournament `L` on `Fin 7` has distinct vertices `v₅ ≠ v₆` such that
`{x ∈ Fin 7 \ {v₅, v₆} | L.adj x v₅ ≠ L.adj x v₆}` has cardinality `2` or `3`! -/
lemma exists_pair_23_n7 (L : Tournament (Fin 7)) :
    ∃ v₅ v₆ : Fin 7, v₅ ≠ v₆ ∧
      ((Finset.univ.filter fun x : Fin 7 => x ≠ v₅ ∧ x ≠ v₆ ∧ L.adj x v₅ ≠ L.adj x v₆).card = 2 ∨
       (Finset.univ.filter fun x : Fin 7 => x ≠ v₅ ∧ x ≠ v₆ ∧ L.adj x v₅ ≠ L.adj x v₆).card = 3) := by
  let R := {x : Fin 7 // x ≠ 0}
  have hcardR : Fintype.card R = 6 := by
    have : Fintype.card R = (Finset.univ.erase (0 : Fin 7)).card := by
      rw [Fintype.card_subtype]; congr 1
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  -- Switch `L` relative to vertex `0` to obtain a 6-tournament `L'` on `R`:
  let L' : Tournament R :=
    { adj := fun x y => L.adj x.1 y.1 + L.adj 0 x.1 + L.adj 0 y.1
      irrefl := fun x => by
        rw [L.irrefl, zero_add]
        have hzz : ∀ z : ZMod 2, z + z = 0 := by decide
        exact hzz _
      complete := fun x y hxy => by
        have hc := L.complete x.1 y.1 (fun h => hxy (Subtype.ext h))
        have hcomp : ∀ a b c d : ZMod 2, a + b = 1 → (a + c + d) + (b + d + c) = 1 := by decide
        exact hcomp _ _ _ _ hc }
  let indeg : R → ℕ := fun v => (Finset.univ.filter fun x : R => L'.adj x v = 1).card
  -- Relation between `L'` and disagreement in `L` for any `v ∈ R` vs `0`:
  have hdiff_0 : ∀ v : R,
      let S := Finset.univ.filter fun x : Fin 7 => x ≠ v.1 ∧ x ≠ 0 ∧ L.adj x v.1 ≠ L.adj x 0
      S.card = indeg v ∨ S.card + indeg v = 5 := fun v => by
    have hbij : ∀ (P : R → Prop) [DecidablePred P],
        (Finset.univ.filter fun x : Fin 7 => x ≠ v.1 ∧ x ≠ 0 ∧ ∃ hx : x ≠ 0, P ⟨x, hx⟩).card =
        ((Finset.univ.erase v).filter P).card := fun P _ => by
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.2.1⟩)
        (fun x hx => by
          rcases (Finset.mem_filter.mp hx).2 with ⟨hxv, hx0, _, hP⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hxv (congrArg Subtype.val h), Finset.mem_univ _⟩, hP⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y hy => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1 (Subtype.ext h),
          y.2, ⟨y.2, (Finset.mem_filter.mp hy).2⟩⟩, rfl⟩)
    have hind_er : indeg v = ((Finset.univ.erase v).filter fun x : R => L'.adj x v = 1).card := by
      unfold indeg; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun h => ⟨⟨fun hv => by subst hv; simp [L'.irrefl] at h, trivial⟩, h⟩, fun h => h.2⟩
    have hbit : ∀ x : R, x ≠ v → (L.adj x.1 v.1 ≠ L.adj x.1 0 ↔ (L'.adj x v = if L.adj 0 v.1 = 1 then 1 else 0)) := fun x _ => by
      have hc := L.complete 0 x.1 x.2.symm
      dsimp only [L']
      have hiff : ∀ a c d e : ZMod 2, c + d = 1 → (a ≠ d ↔ a + c + e = if e = 1 then 1 else 0) := by decide
      exact hiff _ _ _ _ hc
    by_cases hv0 : L.adj 0 v.1 = 1
    · left
      rw [hind_er]
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.2.1⟩)
        (fun x hx => by
          rcases (Finset.mem_filter.mp hx).2 with ⟨hxv, hx0, hne⟩
          have hxv' : (⟨x, hx0⟩ : R) ≠ v := fun h => hxv (congrArg Subtype.val h)
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv', Finset.mem_univ _⟩,
            by simpa [hv0] using (hbit ⟨x, hx0⟩ hxv').mp hne⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y hy => by
          have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
          exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hyv (Subtype.ext h), y.2,
            (hbit y hyv).mpr (by simpa [hv0] using (Finset.mem_filter.mp hy).2)⟩, rfl⟩)
    · right
      have hS_eq : (Finset.univ.filter fun x : Fin 7 => x ≠ v.1 ∧ x ≠ 0 ∧ L.adj x v.1 ≠ L.adj x 0).card =
          ((Finset.univ.erase v).filter fun x : R => ¬ L'.adj x v = 1).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.2.1⟩)
          (fun x hx => by
            rcases (Finset.mem_filter.mp hx).2 with ⟨hxv, hx0, hne⟩
            have hxv' : (⟨x, hx0⟩ : R) ≠ v := fun h => hxv (congrArg Subtype.val h)
            have h0 := (hbit ⟨x, hx0⟩ hxv').mp hne
            simp only [hv0, ↓reduceIte] at h0
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv', Finset.mem_univ _⟩, by rw [h0]; decide⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun y hy => by
            have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
            have hne1 : L'.adj y v ≠ 1 := (Finset.mem_filter.mp hy).2
            have h0 : L'.adj y v = 0 := by
              have hz : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
              exact hz _ hne1
            exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hyv (Subtype.ext h), y.2,
              (hbit y hyv).mpr (by simp [hv0, h0])⟩, rfl⟩)
      rw [hS_eq, hind_er, add_comm, Finset.card_filter_add_card_filter_not,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardR]
  by_cases hex : ∃ v : R, indeg v = 2 ∨ indeg v = 3
  · rcases hex with ⟨v, hv⟩
    refine ⟨v.1, 0, v.2, ?_⟩
    rcases hdiff_0 v with h | h <;> omega
  · -- Every `v ∈ R` has `indeg v ≤ 1` or `4 ≤ indeg v`!
    push_neg at hex
    have hdeg_le5 : ∀ v : R, indeg v ≤ 5 := fun v => by
      have : indeg v ≤ (Finset.univ.erase v).card := by
        refine Finset.card_le_card fun x hx => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h; subst h; exact absurd (Finset.mem_filter.mp hx).2 (by simp [L'.irrefl])
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardR] at this; exact this
    have hsplit : ∀ v : R, indeg v ≤ 1 ∨ 4 ≤ indeg v := fun v => by
      have := hdeg_le5 v; have := (hex v).1; have := (hex v).2; omega
    let Slo := Finset.univ.filter fun v : R => indeg v ≤ 1
    let Shi := Finset.univ.filter fun v : R => 4 ≤ indeg v
    -- Helper: sum of internal edges in any subset `T ⊆ R` satisfies `2 * ∑_{v ∈ T} |{x ∈ T | L'.adj x v = 1}| = T.card * (T.card - 1)`!
    have hintern : ∀ T : Finset R,
        2 * (∑ v ∈ T, (T.filter fun x => L'.adj x v = 1).card) = T.card * (T.card - 1) := fun T => by
      have h1 : (∑ v ∈ T, (T.filter fun x => L'.adj x v = 1).card) +
          (∑ v ∈ T, (T.filter fun x => L'.adj v x = 1).card) = T.card * (T.card - 1) := by
        have hswap : (∑ v ∈ T, (T.filter fun x => L'.adj v x = 1).card) =
            ∑ v ∈ T, (T.filter fun x => L'.adj x v = 1).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        have hsum_v : ∀ v ∈ T, (T.filter fun x => L'.adj x v = 1).card +
            (T.filter fun x => L'.adj v x = 1).card = (T.erase v).card := fun v hv => by
          have hdisj : Disjoint (T.filter fun x => L'.adj x v = 1) (T.filter fun x => L'.adj v x = 1) := by
            rw [Finset.disjoint_filter]; intro x _ h1 h2
            have hne : x ≠ v := fun h => by subst h; simp [L'.irrefl] at h1
            have hc := L'.complete x v hne; rw [h1, h2] at hc; exact absurd hc (by decide)
          rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro (⟨hx, h1⟩ | ⟨hx, h2⟩)
            · exact ⟨fun h => by subst h; simp [L'.irrefl] at h1, hx⟩
            · exact ⟨fun h => by subst h; simp [L'.irrefl] at h2, hx⟩
          · rintro ⟨hxv, hx⟩
            have hc := L'.complete x v hxv
            have : ∀ a b : ZMod 2, a + b = 1 → a = 1 ∨ b = 1 := by decide
            rcases this _ _ hc with h1 | h2
            · exact Or.inl ⟨hx, h1⟩
            · exact Or.inr ⟨hx, h2⟩
        rw [Finset.sum_congr rfl hsum_v, Finset.sum_congr rfl fun v hv => Finset.card_erase_of_mem hv,
            Finset.sum_const, smul_eq_mul]
      have hswap : (∑ v ∈ T, (T.filter fun x => L'.adj v x = 1).card) =
          ∑ v ∈ T, (T.filter fun x => L'.adj x v = 1).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      omega
    -- Deduce `Slo.card ≤ 3` and `Shi.card ≤ 3`, hence `Slo.card = 3` and `Shi.card = 3`!
    have hSlo_le : Slo.card ≤ 3 := by
      have hhi : ∑ v ∈ Slo, (Slo.filter fun x => L'.adj x v = 1).card ≤ Slo.card := by
        calc ∑ v ∈ Slo, (Slo.filter fun x => L'.adj x v = 1).card
            ≤ ∑ v ∈ Slo, indeg v := Finset.sum_le_sum fun v _ => Finset.card_le_card fun x hx =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
          _ ≤ ∑ _v ∈ Slo, 1 := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
          _ = Slo.card := by simp
      have hi := hintern Slo
      by_contra hgt; push_neg at hgt
      have hge4 : 4 ≤ Slo.card := hgt
      have hmul : 3 * Slo.card ≤ Slo.card * (Slo.card - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hShi_le : Shi.card ≤ 3 := by
      -- For every `v ∈ Shi`, out-degree `|{x : L'.adj v x = 1}| = 5 - indeg v ≤ 1`!
      have hout : ∀ v ∈ Shi, (Shi.filter fun x => L'.adj v x = 1).card ≤ 1 := fun v hv => by
        have hdisj : Disjoint (Finset.univ.filter fun x : R => L'.adj x v = 1)
            (Finset.univ.filter fun x : R => L'.adj v x = 1) := by
          rw [Finset.disjoint_filter]; intro x _ h1 h2
          have hne : x ≠ v := fun h => by subst h; simp [L'.irrefl] at h1
          have hc := L'.complete x v hne; rw [h1, h2] at hc; exact absurd hc (by decide)
        have hunion : (Finset.univ.filter fun x : R => L'.adj x v = 1) ∪
            (Finset.univ.filter fun x : R => L'.adj v x = 1) = Finset.univ.erase v := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro (h1 | h2)
            · exact ⟨fun h => by subst h; simp [L'.irrefl] at h1, trivial⟩
            · exact ⟨fun h => by subst h; simp [L'.irrefl] at h2, trivial⟩
          · rintro ⟨hxv, _⟩
            have hc := L'.complete x v hxv
            have : ∀ a b : ZMod 2, a + b = 1 → a = 1 ∨ b = 1 := by decide
            exact this _ _ hc
        have htot : indeg v + (Finset.univ.filter fun x : R => L'.adj v x = 1).card = 5 := by
          change (Finset.univ.filter fun x : R => L'.adj x v = 1).card + _ = 5
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, hcardR]
        have hge4 : 4 ≤ indeg v := (Finset.mem_filter.mp hv).2
        have hle : (Shi.filter fun x => L'.adj v x = 1).card ≤ (Finset.univ.filter fun x : R => L'.adj v x = 1).card :=
          Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        omega
      have hswap : (∑ v ∈ Shi, (Shi.filter fun x => L'.adj x v = 1).card) =
          ∑ v ∈ Shi, (Shi.filter fun x => L'.adj v x = 1).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have hhi : ∑ v ∈ Shi, (Shi.filter fun x => L'.adj x v = 1).card ≤ Shi.card := by
        rw [hswap]
        calc ∑ v ∈ Shi, (Shi.filter fun x => L'.adj v x = 1).card
            ≤ ∑ _v ∈ Shi, 1 := Finset.sum_le_sum hout
          _ = Shi.card := by simp
      have hi := hintern Shi
      by_contra hgt; push_neg at hgt
      have hge4 : 4 ≤ Shi.card := hgt
      have hmul : 3 * Shi.card ≤ Shi.card * (Shi.card - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hpart_card : Slo.card + Shi.card = 6 := by
      have hdisj : Disjoint Slo Shi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hunion : Slo ∪ Shi = Finset.univ := by
        ext v; simp only [Slo, Shi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hsplit v
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcardR]
    have hSlo3 : Slo.card = 3 := by omega
    have hShi3 : Shi.card = 3 := by omega
    -- Every `v ∈ Slo` has `indeg v = 1` AND ALL its in-neighbors lie in `Slo`; every `v ∈ Shi` has `outdeg = 1` AND ALL its out-neighbors lie in `Shi`!
    have hSlo_in : ∀ u ∈ Slo, (Slo.filter fun x => L'.adj x u = 1).card = 1 ∧
        ∀ y ∈ Shi, L'.adj y u = 0 := by
      have hsum_eq : ∑ v ∈ Slo, (Slo.filter fun x => L'.adj x v = 1).card = 3 := by
        have := hintern Slo; rw [hSlo3] at this; omega
      have hle_ind : ∀ v ∈ Slo, (Slo.filter fun x => L'.adj x v = 1).card ≤ indeg v := fun v _ =>
        Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hle1 : ∀ v ∈ Slo, indeg v ≤ 1 := fun v hv => (Finset.mem_filter.mp hv).2
      have heq1 : ∀ v ∈ Slo, (Slo.filter fun x => L'.adj x v = 1).card = 1 ∧ indeg v = 1 := by
        intro v hv
        have h1 : (Slo.filter fun x => L'.adj x v = 1).card ≤ 1 := le_trans (hle_ind v hv) (hle1 v hv)
        have h2 : indeg v ≤ 1 := hle1 v hv
        by_contra hne
        have hlt : (Slo.filter fun x => L'.adj x v = 1).card < 1 ∨ indeg v < 1 := by omega
        have hlt' : (Slo.filter fun x => L'.adj x v = 1).card < 1 := by
          rcases hlt with h | h; exact h; exact lt_of_le_of_lt (hle_ind v hv) h
        have hsum_lt : ∑ w ∈ Slo, (Slo.filter fun x => L'.adj x w = 1).card < ∑ _w ∈ Slo, 1 :=
          Finset.sum_lt_sum (fun w hw => le_trans (hle_ind w hw) (hle1 w hw)) ⟨v, hv, hlt'⟩
        simp [hSlo3] at hsum_lt; omega
      intro u hu
      refine ⟨(heq1 u hu).1, fun y hy => ?_⟩
      by_contra hne0
      have hy1 : L'.adj y u = 1 := by
        have hz : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact hz _ hne0
      have hy_not_Slo : y ∉ Slo := fun h => by
        have h1 := (Finset.mem_filter.mp h).2; have h2 := (Finset.mem_filter.mp hy).2; omega
      have hss : insert y (Slo.filter fun x => L'.adj x u = 1) ⊆ Finset.univ.filter fun x : R => L'.adj x u = 1 := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2⟩
      have hcard_le := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem (fun h => hy_not_Slo (Finset.mem_filter.mp h).1), (heq1 u hu).1] at hcard_le
      change 2 ≤ indeg u at hcard_le; have := (heq1 u hu).2; omega
    have hShi_in : ∀ v ∈ Shi, (Shi.filter fun x => L'.adj x v = 1).card = 1 ∧
        ∀ x ∈ Slo, L'.adj x v = 1 := by
      have hsum_eq : ∑ v ∈ Shi, (Shi.filter fun x => L'.adj x v = 1).card = 3 := by
        have := hintern Shi; rw [hShi3] at this; omega
      have hall : ∀ v ∈ Shi, ∀ x ∈ Slo, L'.adj x v = 1 := fun v hv x hx => by
        have h0 := (hSlo_in x hx).2 v hv
        have hne : x ≠ v := fun h => by
          subst h; have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hv).2; omega
        have hc := L'.complete x v hne; rw [h0, add_zero] at hc; exact hc
      have hle1 : ∀ v ∈ Shi, (Shi.filter fun x => L'.adj x v = 1).card ≤ 1 := fun v hv => by
        -- `indeg v ≥ 4`, all 3 of `Slo` beat `v`, so at least 1 of `Shi` beats `v`!
        -- Wait: `hsum_eq = 3` and each term `≥ 1` ⇒ EVERY term `= 1`!
        have hge1 : ∀ w ∈ Shi, 1 ≤ (Shi.filter fun x => L'.adj x w = 1).card := fun w hw => by
          by_contra h0; push_neg at h0
          have hsub : (Finset.univ.filter fun x : R => L'.adj x w = 1) ⊆ Slo := by
            intro x hx
            rcases hsplit x with hlo | hhi
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
            · exfalso
              have hx_mem : x ∈ Shi.filter fun x => L'.adj x w = 1 :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩, (Finset.mem_filter.mp hx).2⟩
              exact absurd (Finset.card_pos.mpr ⟨x, hx_mem⟩) (by omega)
          have := Finset.card_le_card hsub; rw [hSlo3] at this
          have h4 := (Finset.mem_filter.mp hw).2; change indeg w ≤ 3 at this; omega
        by_contra hgt; push_neg at hgt
        have hsum_gt : ∑ _w ∈ Shi, 1 < ∑ w ∈ Shi, (Shi.filter fun x => L'.adj x w = 1).card :=
          Finset.sum_lt_sum hge1 ⟨v, hv, hgt⟩
        simp [hShi3] at hsum_gt; omega
      have hge1 : ∀ w ∈ Shi, 1 ≤ (Shi.filter fun x => L'.adj x w = 1).card := fun w hw => by
        by_contra h0; push_neg at h0
        have hsub : (Finset.univ.filter fun x : R => L'.adj x w = 1) ⊆ Slo := by
          intro x hx
          rcases hsplit x with hlo | hhi
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
          · exfalso
            have hx_mem : x ∈ Shi.filter fun x => L'.adj x w = 1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩, (Finset.mem_filter.mp hx).2⟩
            exact absurd (Finset.card_pos.mpr ⟨x, hx_mem⟩) (by omega)
        have := Finset.card_le_card hsub; rw [hSlo3] at this
        have h4 := (Finset.mem_filter.mp hw).2; change indeg w ≤ 3 at this; omega
      intro v hv; exact ⟨le_antisymm (hle1 v hv) (hge1 v hv), hall v hv⟩
    -- Pick ANY `u ∈ Slo` and `v ∈ Shi`! In `L'`, `u` and `v` disagree on EXACTLY `2` of the 5 remaining vertices!
    rcases Finset.card_pos.mp (by omega : 0 < Slo.card) with ⟨u, hu⟩
    rcases Finset.card_pos.mp (by omega : 0 < Shi.card) with ⟨v, hv⟩
    have huv : u ≠ v := fun h => by
      subst h; have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2; omega
    refine ⟨u.1, v.1, fun h => huv (Subtype.ext h), ?_⟩
    -- Compare `L.adj x u.1 ≠ L.adj x v.1` with `L'.adj x u ≠ L'.adj x v` (for `x ≠ 0`) and `L.adj 0 u.1 ≠ L.adj 0 v.1`!
    -- For `x ∈ R \ {u, v}`: `L'.adj x u + L'.adj x v = L.adj x.1 u.1 + L.adj x.1 v.1 + (L.adj 0 u.1 + L.adj 0 v.1)`!
    -- Count of `x ∈ R \ {u, v}` where `L'.adj x u ≠ L'.adj x v` is EXACTLY `2` (1 in `Slo.erase u` + 1 in `Shi.erase v`)!
    let D' := ((Finset.univ.erase u).erase v).filter fun x : R => L'.adj x u ≠ L'.adj x v
    have hD'_card : D'.card = 2 := by
      let D_lo := (Slo.erase u).filter fun x : R => L'.adj x u = 0
      let D_hi := (Shi.erase v).filter fun x : R => L'.adj x v = 1
      have hD_lo_card : D_lo.card = 1 := by
        have h1 : (Slo.erase u).filter (fun x : R => L'.adj x u = 1) = Slo.filter (fun x : R => L'.adj x u = 1) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hx⟩, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨⟨fun h' => by subst h'; simp [L'.irrefl] at h, hx⟩, h⟩⟩
        have h2 := Finset.card_filter_add_card_filter_not (s := Slo.erase u) (p := fun x : R => L'.adj x u = 1)
        rw [h1, (hSlo_in u hu).1, Finset.card_erase_of_mem hu, hSlo3] at h2
        have hneg : (Slo.erase u).filter (fun x : R => ¬ L'.adj x u = 1) = D_lo := by
          ext x; simp only [D_lo, Finset.mem_filter]
          have : ∀ z : ZMod 2, (¬ z = 1) ↔ z = 0 := by decide
          simp [this]
        rw [hneg] at h2; omega
      have hD_hi_card : D_hi.card = 1 := by
        have h1 : D_hi = Shi.filter (fun x : R => L'.adj x v = 1) := by
          ext x; simp only [D_hi, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hx⟩, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨⟨fun h' => by subst h'; simp [L'.irrefl] at h, hx⟩, h⟩⟩
        rw [h1, (hShi_in v hv).1]
      have hD'_eq : D' = D_lo ∪ D_hi := by
        ext x; simp only [D', D_lo, D_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨⟨hxv, hxu⟩, hne⟩
          rcases hsplit x with hlo | hhi
          · have hxS : x ∈ Slo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
            have hxv1 := (hShi_in v hv).2 x hxS
            rw [hxv1] at hne
            have h0 : L'.adj x u = 0 := by
              have hz : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
              exact hz _ hne
            exact Or.inl ⟨⟨hxu, hxS⟩, h0⟩
          · have hxS : x ∈ Shi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩
            have hxu0 := (hSlo_in u hu).2 x hxS
            rw [hxu0] at hne
            have h1 : L'.adj x v = 1 := by
              have hz : ∀ z : ZMod 2, (0 : ZMod 2) ≠ z → z = 1 := by decide
              exact hz _ hne
            exact Or.inr ⟨⟨hxv, hxS⟩, h1⟩
        · rintro (⟨⟨hxu, hxS⟩, h0⟩ | ⟨⟨hxv, hxS⟩, h1⟩)
          · have hxv : x ≠ v := fun h => by subst h; have := (Finset.mem_filter.mp hxS).2; have := (Finset.mem_filter.mp hv).2; omega
            have hxv1 := (hShi_in v hv).2 x hxS
            exact ⟨⟨hxv, hxu⟩, by rw [h0, hxv1]; decide⟩
          · have hxu : x ≠ u := fun h => by subst h; have := (Finset.mem_filter.mp hxS).2; have := (Finset.mem_filter.mp hu).2; omega
            have hxu0 := (hSlo_in u hu).2 x hxS
            exact ⟨⟨hxv, hxu⟩, by rw [hxu0, h1]; decide⟩
      have hdisj : Disjoint D_lo D_hi := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have a1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2).2
        have a2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h2).1).2).2; omega
      rw [hD'_eq, Finset.card_union_of_disjoint hdisj, hD_lo_card, hD_hi_card]
    -- Map `D'` (size 2) to `Fin 7 \ {u.1, v.1}`: if `L.adj 0 u.1 = L.adj 0 v.1`, count is `2` (0 agrees); else `1 + (4 - 2) = 3`!
    let S7 := Finset.univ.filter fun x : Fin 7 => x ≠ u.1 ∧ x ≠ v.1 ∧ L.adj x u.1 ≠ L.adj x v.1
    by_cases h0uv : L.adj 0 u.1 = L.adj 0 v.1
    · left
      have hcard_eq : S7.card = D'.card := by
        refine Finset.card_bij (fun x hx => ⟨x, fun h0 => by
            subst h0; exact (Finset.mem_filter.mp hx).2.2.2 h0uv⟩)
          (fun x hx => by
            rcases (Finset.mem_filter.mp hx).2 with ⟨hxu, hxv, hne⟩
            have hx0 : x ≠ 0 := fun h0 => by subst h0; exact hne h0uv
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hxv (congrArg Subtype.val h),
              Finset.mem_erase.mpr ⟨fun h => hxu (congrArg Subtype.val h), Finset.mem_univ _⟩⟩, ?_⟩
            dsimp only [L']; rw [h0uv]; intro heq; exact hne (add_right_cancel (add_right_cancel heq)))
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun y hy => by
            have hyv := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
            have hyu := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2).1
            have hne := (Finset.mem_filter.mp hy).2
            refine ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hyu (Subtype.ext h),
              fun h => hyv (Subtype.ext h), ?_⟩, rfl⟩
            intro heq; exact hne (by dsimp only [L']; rw [heq, h0uv]))
      rw [hcard_eq, hD'_card]
    · right
      -- `0 ∈ S7`, and for `y ∈ (Finset.univ.erase u).erase v`, `y.1 ∈ S7 ↔ y ∉ D'`!
      have h0_mem : (0 : Fin 7) ∈ S7 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2.symm, v.2.symm, h0uv⟩
      have hrest : (S7.erase 0).card = (((Finset.univ.erase u).erase v).filter fun x : R => ¬ L'.adj x u ≠ L'.adj x v).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
          (fun x hx => by
            have hx0 := (Finset.mem_erase.mp hx).1
            rcases (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2 with ⟨hxu, hxv, hne⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hxv (congrArg Subtype.val h),
              Finset.mem_erase.mpr ⟨fun h => hxu (congrArg Subtype.val h), Finset.mem_univ _⟩⟩, ?_⟩
            dsimp only [L']
            have : ∀ a b c d e : ZMod 2, a ≠ b → d ≠ e → ¬ (a + c + d ≠ b + c + e) := by decide
            exact this _ _ _ _ _ hne h0uv)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun y hy => by
            have hyv := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
            have hyu := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2).1
            have hnn := (Finset.mem_filter.mp hy).2
            refine ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h => hyu (Subtype.ext h), fun h => hyv (Subtype.ext h), ?_⟩⟩, rfl⟩
            dsimp only [L'] at hnn
            have : ∀ a b c d e : ZMod 2, ¬ (a + c + d ≠ b + c + e) → d ≠ e → a ≠ b := by decide
            exact this _ _ _ _ _ hnn h0uv)
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ.erase u).erase v) (p := fun x : R => L'.adj x u ≠ L'.adj x v)
      have hcard_er : ((Finset.univ.erase u).erase v).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardR]
      rw [hcard_er] at htot
      change D'.card + _ = 4 at htot
      have hS7_er := Finset.card_erase_of_mem h0_mem
      have hS7_pos : 1 ≤ S7.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
      change S7.card = 3
      omega

/-- **4-Line XOR Non-Constancy Lemma (`exists_nonconst_pair_n5`):**
In ANY tournament `L₅` on a 5-element set `R'`, there exist distinct `v₃ ≠ v₄` and distinct
`x, y ∈ R' \ {v₃, v₄}` with `L₅.adj v₃ x + L₅.adj v₄ x ≠ L₅.adj v₃ y + L₅.adj v₄ y`! -/
lemma exists_nonconst_pair_n5 {R' : Type*} [Fintype R'] [DecidableEq R']
    (hcard : Fintype.card R' = 5) (L₅ : Tournament R') :
    ∃ (v₃ v₄ : R'), v₃ ≠ v₄ ∧
      ∃ (x y : R'), x ≠ v₃ ∧ x ≠ v₄ ∧ y ≠ v₃ ∧ y ≠ v₄ ∧
        L₅.adj v₃ x + L₅.adj v₄ x ≠ L₅.adj v₃ y + L₅.adj v₄ y := by
  by_contra hall
  push_neg at hall
  -- Pick 4 distinct vertices `a, b, c, d ∈ R'` via `e : Fin 5 ≃ R'`:
  let e : Fin 5 ≃ R' := (Fintype.equivFinOfCardEq hcard).symm
  let a := e 0; let b := e 1; let c := e 2; let d := e 3
  have hab : a ≠ b := fun h => by have := e.injective h; simp at this
  have hac : a ≠ c := fun h => by have := e.injective h; simp at this
  have had : a ≠ d := fun h => by have := e.injective h; simp at this
  have hbc : b ≠ c := fun h => by have := e.injective h; simp at this
  have hbd : b ≠ d := fun h => by have := e.injective h; simp at this
  have hcd : c ≠ d := fun h => by have := e.injective h; simp at this
  have h1 := hall a b hab c d hac.symm hbc.symm had.symm hbd.symm
  have h2 := hall a c hac b d hab.symm hbc had.symm hcd.symm
  have h3 := hall b c hbc a d hab hac hbd.symm hcd.symm
  have hcab := L₅.complete a b hab
  have hcac := L₅.complete a c hac
  have hcbc := L₅.complete b c hbc
  -- `h1 + h2 + h3` cancels all `d`-terms and leaves `(L a b + L b a) + (L a c + L c a) + (L b c + L c b) = 1 + 1 + 1 = 1 = 0`!
  have hsum : (L₅.adj a c + L₅.adj b c) + (L₅.adj a b + L₅.adj c b) + (L₅.adj b a + L₅.adj c a) =
      (L₅.adj a d + L₅.adj b d) + (L₅.adj a d + L₅.adj c d) + (L₅.adj b d + L₅.adj c d) := by
    rw [h1, h2, h3]
  have hLHS : (L₅.adj a c + L₅.adj b c) + (L₅.adj a b + L₅.adj c b) + (L₅.adj b a + L₅.adj c a) = (1 : ZMod 2) := by
    calc _ = (L₅.adj a b + L₅.adj b a) + (L₅.adj a c + L₅.adj c a) + (L₅.adj b c + L₅.adj c b) := by ring
      _ = 1 + 1 + 1 := by rw [hcab, hcac, hcbc]
      _ = 1 := by decide
  have hRHS : (L₅.adj a d + L₅.adj b d) + (L₅.adj a d + L₅.adj c d) + (L₅.adj b d + L₅.adj c d) = (0 : ZMod 2) := by
    calc _ = (L₅.adj a d + L₅.adj a d) + (L₅.adj b d + L₅.adj b d) + (L₅.adj c d + L₅.adj c d) := by ring
      _ = 0 := by simp only [char2_add_self, add_zero]
  rw [hLHS, hRHS] at hsum
  exact absurd hsum (by decide)

/-- **Bottom-Right 2×2 Hankel Non-Vanishing (`det_H2_ne_zero_n5`):**
For ANY char-2 field `K`, ANY 5-element set `R'`, ANY injective `w : R' → K`, and ANY
`f : R' → ZMod 2` with `|{x : f x = 1}| ∈ {2, 3}`, the `2 × 2` Hankel matrix
`H₂(i, j) = ∑_{x ∈ R'} f x * lagWt w x * w x ^ (i + j)` has `det ≠ 0`! -/
lemma det_H2_ne_zero_n5 {R' K : Type*} [Fintype R'] [DecidableEq R'] [Field K] [CharP K 2]
    (hcard : Fintype.card R' = 5) {w : R' → K} (hw : Function.Injective w)
    (f : R' → ZMod 2)
    (hf : (Finset.univ.filter fun x : R' => f x = 1).card = 2 ∨
          (Finset.univ.filter fun x : R' => f x = 1).card = 3) :
    (Matrix.of fun i j : Fin 2 =>
      ∑ x : R', tourEntry (K := K) (f x) * lagWt w x * w x ^ (i.1 + j.1)).det ≠ 0 := by
  -- Helper: if `S.card = 2`, `det [[∑_S λ, ∑_S λ w], [∑_S λ w, ∑_S λ w^2]] = λ_p λ_q (w_p + w_q)^2 ≠ 0`!
  have hcard2 : ∀ S : Finset R', S.card = 2 →
      (Matrix.of fun i j : Fin 2 => ∑ x ∈ S, lagWt w x * w x ^ (i.1 + j.1)).det ≠ 0 := fun S hS => by
    rcases Finset.card_eq_two.mp hS with ⟨p, q, hpq, rfl⟩
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, add_zero, zero_add, pow_zero, pow_one, mul_one,
      Finset.sum_pair hpq, char2_sub_eq_add]
    have hdet : (lagWt w p + lagWt w q) * (lagWt w p * w p ^ 2 + lagWt w q * w q ^ 2) +
        (lagWt w p * w p + lagWt w q * w q) * (lagWt w p * w p + lagWt w q * w q) =
        lagWt w p * lagWt w q * (w p + w q) ^ 2 := by
      rw [char2_add_sq]
      have h2 : (2 : K) = 0 := by
        calc (2 : K) = (1 : K) + 1 := by norm_num
          _ = 0 := char2_add_self 1
      calc (lagWt w p + lagWt w q) * (lagWt w p * w p ^ 2 + lagWt w q * w q ^ 2) +
            (lagWt w p * w p + lagWt w q * w q) * (lagWt w p * w p + lagWt w q * w q)
          = lagWt w p * lagWt w q * (w p ^ 2 + w q ^ 2) +
            (2 : K) * (lagWt w p ^ 2 * w p ^ 2 + lagWt w q ^ 2 * w q ^ 2 + lagWt w p * lagWt w q * w p * w q) := by ring
        _ = lagWt w p * lagWt w q * (w p ^ 2 + w q ^ 2) := by rw [h2, zero_mul, add_zero]
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (lagWt_ne_zero hw p) (lagWt_ne_zero hw q))
      (pow_ne_zero 2 (by rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr fun h => hpq (hw h)))
  let S := Finset.univ.filter fun x : R' => f x = 1
  have hsum_S : ∀ k : ℕ, (∑ x : R', tourEntry (K := K) (f x) * lagWt w x * w x ^ k) =
      ∑ x ∈ S, lagWt w x * w x ^ k := fun k => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : R' => f x = 1)]
    have h1 : (∑ x ∈ S, tourEntry (K := K) (f x) * lagWt w x * w x ^ k) = ∑ x ∈ S, lagWt w x * w x ^ k :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2, tourEntry_one, one_mul]
    have h2 : (∑ x ∈ Finset.univ.filter (fun x : R' => ¬ f x = 1), tourEntry (K := K) (f x) * lagWt w x * w x ^ k) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have h0 : f x = 0 := by
          have hz : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
          exact hz _ (Finset.mem_filter.mp hx).2
        rw [h0, tourEntry_zero, zero_mul, zero_mul]
    rw [h1, h2, add_zero]
  simp_rw [hsum_S]
  rcases hf with h2 | h3
  · exact hcard2 S h2
  · -- Replace `S` (size 3) by `Sᶜ := Finset.univ \ S` (size 2) using `∑_{x ∈ R'} λ_x w_x^k = 0` (`k ≤ 2 < 4`)!
    let Sc := Finset.univ \ S
    have hSc_card : Sc.card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hcard, h3]
    have hcompl : ∀ i j : Fin 2, (∑ x ∈ S, lagWt w x * w x ^ (i.1 + j.1)) =
        ∑ x ∈ Sc, lagWt w x * w x ^ (i.1 + j.1) := fun i j => by
      have htot : (∑ x ∈ S, lagWt w x * w x ^ (i.1 + j.1)) + (∑ x ∈ Sc, lagWt w x * w x ^ (i.1 + j.1)) = 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        exact lagWt_sum_pow_zero hw (by have := i.2; have := j.2; omega)
      have := congrArg (· + ∑ x ∈ Sc, lagWt w x * w x ^ (i.1 + j.1)) htot
      rwa [add_assoc, char2_add_self, add_zero, zero_add] at this
    have hmat_eq : (Matrix.of fun i j : Fin 2 => ∑ x ∈ S, lagWt w x * w x ^ (i.1 + j.1)) =
        Matrix.of fun i j : Fin 2 => ∑ x ∈ Sc, lagWt w x * w x ^ (i.1 + j.1) := by
      ext i j; exact hcompl i j
    rw [hmat_eq]; exact hcard2 Sc hSc_card

/-- Helper: sending `w4 v₃ = y⁻¹` on a 4-element set `R4` (with `R3 := {p : R4 // p ≠ v₃}`) lifts
non-vanishing of `∑_{p ∈ R3} (L₅ v₃ p + L₅ v₄ p) λ_p` to non-vanishing of `S4(w4)`! -/
private lemma n5_S4_step {R' K0 : Type} [Fintype R'] [DecidableEq R'] [Field K0] [CharP K0 2]
    (L₅ : Tournament R') (v₄ : R') (v₃' : {p : R' // p ≠ v₄})
    (hcard3 : Fintype.card {p : {p : R' // p ≠ v₄} // p ≠ v₃'} = 3)
    {w3 : {p : {p : R' // p ≠ v₄} // p ≠ v₃'} → K0} (hw3 : Function.Injective w3)
    (hsum3_ne : (∑ p : {p : {p : R' // p ≠ v₄} // p ≠ v₃'},
      tourEntry (K := K0) (L₅.adj v₃'.1 p.1.1 + L₅.adj v₄ p.1.1) * lagWt w3 p) ≠ 0) :
    ∃ (w4 : {p : R' // p ≠ v₄} → RatFunc K0), Function.Injective w4 ∧
      (∑ p : {p : R' // p ≠ v₄}, ∑ q : {p : R' // p ≠ v₄},
        tourEntry (K := RatFunc K0) (L₅.adj p.1 q.1) * lagWt w4 p * lagWt w4 q * (w4 p + w4 q) ^ 2 * w4 p) +
      (∑ p : {p : R' // p ≠ v₄},
        tourEntry (K := RatFunc K0) (L₅.adj v₄ p.1) * lagWt w4 p) ≠ 0 := by
  let R4 := {p : R' // p ≠ v₄}
  let R3 := {p : R4 // p ≠ v₃'}
  let K1 := RatFunc K0
  let y : K1 := RatFunc.X
  have hy_eps : (eps0 (K := K0) : K1) = y := eps0_val
  have hy_ne : y ≠ 0 := by rw [← hy_eps]; exact eps0_ne_zero
  let w4 : R4 → K1 := fun p => if hp : p = v₃' then y⁻¹ else C0 (w3 ⟨p, hp⟩)
  have hw4_v3 : w4 v₃' = y⁻¹ := by simp [w4]
  have hw4_R3 : ∀ p : R3, w4 p.1 = C0 (w3 p) := fun p => by simp [w4, p.2]
  have hw4_inj : Function.Injective w4 := by
    intro a b hab
    by_cases ha : a = v₃' <;> by_cases hb : b = v₃'
    · rw [ha, hb]
    · rw [ha, hw4_v3, hw4_R3 ⟨b, hb⟩] at hab
      have h1 : (eps0 * C0 (w3 ⟨b, hb⟩) : Reg0 K0) = 1 :=
        Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one, hy_eps, ← hab, mul_inv_cancel₀ hy_ne])
      have := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_eps0, zero_mul] at this
      exact absurd this zero_ne_one
    · rw [hb, hw4_v3, hw4_R3 ⟨a, ha⟩] at hab
      have h1 : (eps0 * C0 (w3 ⟨a, ha⟩) : Reg0 K0) = 1 :=
        Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one, hy_eps, hab, mul_inv_cancel₀ hy_ne])
      have := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_eps0, zero_mul] at this
      exact absurd this zero_ne_one
    · rw [hw4_R3 ⟨a, ha⟩, hw4_R3 ⟨b, hb⟩] at hab
      have hev := congrArg eval0 (Subtype.ext hab : C0 (w3 ⟨a, ha⟩) = C0 (w3 ⟨b, hb⟩))
      simp only [eval0_C0] at hev; exact congrArg Subtype.val (hw3 hev)
  refine ⟨w4, hw4_inj, ?_⟩
  let f3 : R3 → Reg0 K0 := fun p => 1 + eps0 * C0 (w3 p)
  have hf3_ev : ∀ p : R3, eval0 (f3 p) = 1 := fun p => by
    simp only [f3, map_add, map_one, map_mul, eval0_eps0, eval0_C0, zero_mul, add_zero]
  have hf3_ne : ∀ p : R3, eval0 (f3 p) ≠ 0 := fun p => by rw [hf3_ev]; exact one_ne_zero
  have hp_v3 : ∀ p : R3, w4 p.1 + w4 v₃' = (f3 p : K1) * y⁻¹ := fun p => by
    rw [hw4_R3 p, hw4_v3]
    simp only [f3, Subring.coe_add, Subring.coe_one, Subring.coe_mul, hy_eps]
    calc (C0 (w3 p) : K1) + y⁻¹ = (C0 (w3 p) : K1) * (y * y⁻¹) + y⁻¹ := by rw [mul_inv_cancel₀ hy_ne, mul_one]
      _ = _ := by ring
  let lagReg3 : R3 → Reg0 K0 := fun p => C0 (lagWt w3 p) * invReg0 (f3 p) (hf3_ne p)
  have hlagReg3_ev : ∀ p : R3, eval0 (lagReg3 p) = lagWt w3 p := fun p => by
    simp only [lagReg3, map_mul, eval0_C0, eval0_invReg0, hf3_ev, inv_one, mul_one]
  have hlag4_R3 : ∀ p : R3, lagWt w4 p.1 = (lagReg3 p : K1) * y := fun p => by
    unfold lagWt
    have hv_mem : v₃' ∈ (Finset.univ : Finset R4).erase p.1 := Finset.mem_erase.mpr ⟨p.2.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hv_mem]; simp_rw [char2_sub_eq_add]
    have hprod : (∏ r ∈ ((Finset.univ : Finset R4).erase p.1).erase v₃', (w4 p.1 + w4 r)) =
        (C0 (∏ q ∈ (Finset.univ : Finset R3).erase p, (w3 p + w3 q)) : K1) := by
      rw [C0_val, map_prod]
      refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
        (fun r hr => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun q hq => ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
        (fun r hr => by rw [hw4_R3 p, hw4_R3 ⟨r, (Finset.mem_erase.mp hr).1⟩, C0_val, C0_val, map_add])
    have hlag0 : (C0 (lagWt w3 p) : K1) = ((C0 (∏ q ∈ (Finset.univ : Finset R3).erase p, (w3 p + w3 q)) : K1))⁻¹ := by
      rw [C0_val, C0_val, lagWt, map_inv₀, map_prod, map_prod]
      congr 1; refine Finset.prod_congr rfl fun q _ => by rw [char2_sub_eq_add]
    rw [hprod, hp_v3 p, mul_inv, mul_inv, inv_inv]
    simp only [lagReg3, Subring.coe_mul, invReg0_val, hlag0]; ring
  let prodF3 : Reg0 K0 := ∏ p : R3, f3 p
  have hprodF3_ev : eval0 prodF3 = 1 := by simp only [prodF3, map_prod, hf3_ev, Finset.prod_const_one]
  let lagRegV3 : Reg0 K0 := invReg0 prodF3 (by rw [hprodF3_ev]; exact one_ne_zero)
  have hlagRegV3_ev : eval0 lagRegV3 = 1 := by simp only [lagRegV3, eval0_invReg0, hprodF3_ev, inv_one]
  have hlag4_v3 : lagWt w4 v₃' = (lagRegV3 : K1) * y ^ 3 := by
    unfold lagWt; simp_rw [char2_sub_eq_add]
    have hprod : (∏ r ∈ (Finset.univ : Finset R4).erase v₃', (w4 v₃' + w4 r)) = (prodF3 : K1) * (y ^ 3)⁻¹ := by
      have hbij : (∏ r ∈ (Finset.univ : Finset R4).erase v₃', (w4 v₃' + w4 r)) = ∏ p : R3, ((f3 p : K1) * y⁻¹) :=
        Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun p _ => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, rfl⟩)
          (fun r hr => by rw [add_comm]; exact hp_v3 ⟨r, (Finset.mem_erase.mp hr).1⟩)
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard3, inv_pow]
      simp only [prodF3, SubmonoidClass.coe_finsetProd]
    rw [hprod, mul_inv, inv_inv]; simp only [lagRegV3, invReg0_val]
  have hteC : ∀ z : ZMod 2, (C0 (tourEntry (K := K0) z) : K1) = tourEntry (K := K1) z := fun z => by
    rw [C0_val, tourEntry_map]
  have hC0_mul : ∀ a b : K0, (C0 (a * b) : K1) = (C0 a : K1) * (C0 b : K1) := fun a b => by
    rw [C0_val, C0_val, C0_val, map_mul]
  have hC0_add : ∀ a b : K0, (C0 (a + b) : K1) = (C0 a : K1) + (C0 b : K1) := fun a b => by
    rw [C0_val, C0_val, C0_val, map_add]
  have hC0_pow : ∀ (a : K0) (k : ℕ), (C0 (a ^ k) : K1) = (C0 a : K1) ^ k := fun a k => by
    rw [C0_val, C0_val, map_pow]
  let R_reg : Reg0 K0 :=
    (eps0 * ∑ p : R3, ∑ q : R3, C0 (tourEntry (K := K0) (L₅.adj p.1.1 q.1.1) * (w3 p + w3 q) ^ 2 * w3 p) * lagReg3 p * lagReg3 q) +
    (eps0 * ∑ p : R3, C0 (tourEntry (K := K0) (L₅.adj p.1.1 v₃'.1) * w3 p) * lagReg3 p * lagRegV3 * f3 p ^ 2) +
    (∑ q : R3, C0 (tourEntry (K := K0) (L₅.adj v₃'.1 q.1.1)) * lagRegV3 * lagReg3 q * f3 q ^ 2) +
    (eps0 ^ 2 * C0 (tourEntry (K := K0) (L₅.adj v₄ v₃'.1)) * lagRegV3) +
    (∑ p : R3, C0 (tourEntry (K := K0) (L₅.adj v₄ p.1.1)) * lagReg3 p)
  have hR_val : (∑ p : R4, ∑ q : R4, tourEntry (K := K1) (L₅.adj p.1 q.1) * lagWt w4 p * lagWt w4 q * (w4 p + w4 q) ^ 2 * w4 p) +
      (∑ p : R4, tourEntry (K := K1) (L₅.adj v₄ p.1) * lagWt w4 p) = y * (R_reg : K1) := by
    have hdbl : (∑ p : R4, ∑ q : R4, tourEntry (K := K1) (L₅.adj p.1 q.1) * lagWt w4 p * lagWt w4 q * (w4 p + w4 q) ^ 2 * w4 p) =
        (∑ p : R3, ∑ q : R3, tourEntry (K := K1) (L₅.adj p.1.1 q.1.1) * lagWt w4 p.1 * lagWt w4 q.1 * (w4 p.1 + w4 q.1) ^ 2 * w4 p.1) +
        (∑ p : R3, tourEntry (K := K1) (L₅.adj p.1.1 v₃'.1) * lagWt w4 p.1 * lagWt w4 v₃' * (w4 p.1 + w4 v₃') ^ 2 * w4 p.1) +
        (∑ q : R3, tourEntry (K := K1) (L₅.adj v₃'.1 q.1.1) * lagWt w4 v₃' * lagWt w4 q.1 * (w4 v₃' + w4 q.1) ^ 2 * w4 v₃') := by
      rw [sum_split_a v₃']
      have h1 : (∑ q : R4, tourEntry (K := K1) (L₅.adj v₃'.1 q.1) * lagWt w4 v₃' * lagWt w4 q * (w4 v₃' + w4 q) ^ 2 * w4 v₃') =
          tourEntry (K := K1) (L₅.adj v₃'.1 v₃'.1) * lagWt w4 v₃' * lagWt w4 v₃' * (w4 v₃' + w4 v₃') ^ 2 * w4 v₃' +
          ∑ q : R3, tourEntry (K := K1) (L₅.adj v₃'.1 q.1.1) * lagWt w4 v₃' * lagWt w4 q.1 * (w4 v₃' + w4 q.1) ^ 2 * w4 v₃' :=
        sum_split_a v₃' _
      have h2 : (∑ p : R3, ∑ q : R4, tourEntry (K := K1) (L₅.adj p.1.1 q.1) * lagWt w4 p.1 * lagWt w4 q * (w4 p.1 + w4 q) ^ 2 * w4 p.1) =
          (∑ p : R3, tourEntry (K := K1) (L₅.adj p.1.1 v₃'.1) * lagWt w4 p.1 * lagWt w4 v₃' * (w4 p.1 + w4 v₃') ^ 2 * w4 p.1) +
          ∑ p : R3, ∑ q : R3, tourEntry (K := K1) (L₅.adj p.1.1 q.1.1) * lagWt w4 p.1 * lagWt w4 q.1 * (w4 p.1 + w4 q.1) ^ 2 * w4 p.1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => sum_split_a v₃' _
      rw [h1, h2, L₅.irrefl, tourEntry_zero]; ring
    rw [hdbl, sum_split_a v₃']
    simp only [R_reg, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
      hy_eps, hC0_mul, hC0_add, hC0_pow, hteC, mul_add]
    have hc1 : y * (y * ∑ p : R3, ∑ q : R3, tourEntry (K := K1) (L₅.adj p.1.1 q.1.1) *
          ((C0 (w3 p) : K1) + C0 (w3 q)) ^ 2 * C0 (w3 p) * lagReg3 p * lagReg3 q) =
        ∑ p : R3, ∑ q : R3, tourEntry (K := K1) (L₅.adj p.1.1 q.1.1) * lagWt w4 p.1 * lagWt w4 q.1 * (w4 p.1 + w4 q.1) ^ 2 * w4 p.1 := by
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [hlag4_R3 p, hlag4_R3 q, hw4_R3 p, hw4_R3 q]; ring
    have hc2 : y * (y * ∑ p : R3, tourEntry (K := K1) (L₅.adj p.1.1 v₃'.1) * C0 (w3 p) * lagReg3 p * lagRegV3 * (f3 p : K1) ^ 2) =
        ∑ p : R3, tourEntry (K := K1) (L₅.adj p.1.1 v₃'.1) * lagWt w4 p.1 * lagWt w4 v₃' * (w4 p.1 + w4 v₃') ^ 2 * w4 p.1 := by
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [hlag4_R3 p, hlag4_v3, hp_v3 p, hw4_R3 p, mul_pow, inv_pow]
      have hy2 : y * y ^ 3 * (y ^ 2)⁻¹ = y * y := by
        calc y * y ^ 3 * (y ^ 2)⁻¹ = (y * y) * (y ^ 2 * (y ^ 2)⁻¹) := by ring
          _ = y * y := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hy_ne), mul_one]
      calc _ = (tourEntry (K := K1) (L₅.adj p.1.1 v₃'.1) * C0 (w3 p) * lagReg3 p * lagRegV3 * (f3 p : K1) ^ 2) * (y * y) := by ring
        _ = _ := by rw [← hy2]; ring
    have hc3 : y * (∑ q : R3, tourEntry (K := K1) (L₅.adj v₃'.1 q.1.1) * lagRegV3 * lagReg3 q * (f3 q : K1) ^ 2) =
        ∑ q : R3, tourEntry (K := K1) (L₅.adj v₃'.1 q.1.1) * lagWt w4 v₃' * lagWt w4 q.1 * (w4 v₃' + w4 q.1) ^ 2 * w4 v₃' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [hlag4_v3, hlag4_R3 q, add_comm (w4 v₃') (w4 q.1), hp_v3 q, hw4_v3, mul_pow, inv_pow]
      have hy1 : y ^ 3 * y * (y ^ 2)⁻¹ * y⁻¹ = y := by
        calc y ^ 3 * y * (y ^ 2)⁻¹ * y⁻¹ = y * (y ^ 2 * (y ^ 2)⁻¹) * (y * y⁻¹) := by ring
          _ = y := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hy_ne), mul_inv_cancel₀ hy_ne, mul_one, mul_one]
      calc _ = (tourEntry (K := K1) (L₅.adj v₃'.1 q.1.1) * lagRegV3 * lagReg3 q * (f3 q : K1) ^ 2) * y := by ring
        _ = (tourEntry (K := K1) (L₅.adj v₃'.1 q.1.1) * lagRegV3 * lagReg3 q * (f3 q : K1) ^ 2) * (y ^ 3 * y * (y ^ 2)⁻¹ * y⁻¹) := by rw [hy1]
        _ = _ := by ring
    have hc4 : y * (y ^ 2 * tourEntry (K := K1) (L₅.adj v₄ v₃'.1) * lagRegV3) =
        tourEntry (K := K1) (L₅.adj v₄ v₃'.1) * lagWt w4 v₃' := by
      rw [hlag4_v3]; ring
    have hc5 : y * (∑ p : R3, tourEntry (K := K1) (L₅.adj v₄ p.1.1) * lagReg3 p) =
        ∑ p : R3, tourEntry (K := K1) (L₅.adj v₄ p.1.1) * lagWt w4 p.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [hlag4_R3 p]; ring
    rw [hc1, hc2, hc3, hc4, hc5]; ring
  rw [hR_val]
  refine mul_ne_zero hy_ne fun h0 => ?_
  have hreg0 : R_reg = 0 := (Reg0 K0).subtype_injective (by simpa using h0)
  have hev := congrArg eval0 hreg0
  simp only [R_reg, map_zero, map_add, map_mul, map_pow, map_sum, eval0_eps0, zero_pow (by norm_num : 2 ≠ 0),
    zero_mul, zero_add, add_zero, eval0_C0, hlagReg3_ev, hlagRegV3_ev, hf3_ev, one_pow, mul_one, one_mul,
    ← Finset.sum_add_distrib] at hev
  have heq : (∑ x : R3, (tourEntry (K := K0) (L₅.adj v₃'.1 x.1.1) * lagWt w3 x +
        tourEntry (K := K0) (L₅.adj v₄ x.1.1) * lagWt w3 x)) =
      ∑ p : R3, tourEntry (K := K0) (L₅.adj v₃'.1 p.1.1 + L₅.adj v₄ p.1.1) * lagWt w3 p :=
    Finset.sum_congr rfl fun p _ => by rw [tourEntry_add]; ring
  rw [heq] at hev; exact hsum3_ne hev

/-- Helper: sending `w5 v₄ = z⁻¹` on a 5-element set `R'` lifts `S4(w4) ≠ 0` to `det T₂(L₅, w5) ≠ 0`! -/
private lemma n5_T2_step {R' K1 : Type} [Fintype R'] [DecidableEq R'] [Field K1] [CharP K1 2]
    (hcard : Fintype.card R' = 5) (L₅ : Tournament R') (v₄ : R')
    {w4 : {p : R' // p ≠ v₄} → K1} (hw4_inj : Function.Injective w4)
    (hS4_ne : (∑ p : {p : R' // p ≠ v₄}, ∑ q : {p : R' // p ≠ v₄},
        tourEntry (K := K1) (L₅.adj p.1 q.1) * lagWt w4 p * lagWt w4 q * (w4 p + w4 q) ^ 2 * w4 p) +
      (∑ p : {p : R' // p ≠ v₄},
        tourEntry (K := K1) (L₅.adj v₄ p.1) * lagWt w4 p) ≠ 0) :
    ∃ (w5 : R' → RatFunc K1), Function.Injective w5 ∧
      (Matrix.of fun b d : Fin 2 =>
        ∑ p : R', ∑ q : R', tourEntry (K := RatFunc K1) (L₅.adj p q) * lagWt w5 p * lagWt w5 q *
          (w5 p + w5 q) ^ 2 * w5 p ^ d.1 * w5 q ^ b.1).det ≠ 0 := by
  let R4 := {p : R' // p ≠ v₄}
  have hcard4 : Fintype.card R4 = 4 := by
    have : Fintype.card R4 = (Finset.univ.erase v₄).card := by rw [Fintype.card_subtype]; congr 1; ext p; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  let K2 := RatFunc K1
  let z : K2 := RatFunc.X
  have hz_eps : (eps0 (K := K1) : K2) = z := eps0_val
  have hz_ne : z ≠ 0 := by rw [← hz_eps]; exact eps0_ne_zero
  let w5 : R' → K2 := fun p => if hp : p = v₄ then z⁻¹ else C0 (w4 ⟨p, hp⟩)
  have hw5_v4 : w5 v₄ = z⁻¹ := by simp [w5]
  have hw5_R4 : ∀ p : R4, w5 p.1 = C0 (w4 p) := fun p => by simp [w5, p.2]
  have hw5_inj : Function.Injective w5 := by
    intro a b hab
    by_cases ha : a = v₄ <;> by_cases hb : b = v₄
    · rw [ha, hb]
    · rw [ha, hw5_v4, hw5_R4 ⟨b, hb⟩] at hab
      have h1 : (eps0 * C0 (w4 ⟨b, hb⟩) : Reg0 K1) = 1 :=
        Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one, hz_eps, ← hab, mul_inv_cancel₀ hz_ne])
      have := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_eps0, zero_mul] at this
      exact absurd this zero_ne_one
    · rw [hb, hw5_v4, hw5_R4 ⟨a, ha⟩] at hab
      have h1 : (eps0 * C0 (w4 ⟨a, ha⟩) : Reg0 K1) = 1 :=
        Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one, hz_eps, hab, mul_inv_cancel₀ hz_ne])
      have := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_eps0, zero_mul] at this
      exact absurd this zero_ne_one
    · rw [hw5_R4 ⟨a, ha⟩, hw5_R4 ⟨b, hb⟩] at hab
      have hev := congrArg eval0 (Subtype.ext hab : C0 (w4 ⟨a, ha⟩) = C0 (w4 ⟨b, hb⟩))
      simp only [eval0_C0] at hev; exact congrArg Subtype.val (hw4_inj hev)
  refine ⟨w5, hw5_inj, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, char2_sub_eq_add]
  have hT_sym_zero : ∀ k : ℕ, k ≤ 1 →
      (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q *
        (w5 p + w5 q) ^ 2 * w5 p ^ k * w5 q ^ k) = 0 := fun k hk => by
    let e : R' ≃ Fin 5 := (Fintype.equivFin R').trans (finCongr hcard)
    let U : R' → R' → K2 := fun p q => lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p ^ k * w5 q ^ k
    let S_lt : Finset (R' × R') := Finset.univ.filter fun pq => (e pq.1).1 < (e pq.2).1
    let S_gt : Finset (R' × R') := Finset.univ.filter fun pq => (e pq.2).1 < (e pq.1).1
    let S_eq : Finset (R' × R') := Finset.univ.filter fun pq => pq.1 = pq.2
    have hpart : (Finset.univ : Finset (R' × R')) = S_lt ∪ S_gt ∪ S_eq := by
      ext ⟨p, q⟩; simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      rcases lt_trichotomy (e p).1 (e q).1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (e.injective (Fin.ext h))
      · exact Or.inl (Or.inr h)
    have hd1 : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd2 : Disjoint (S_lt ∪ S_gt) S_eq := by
      rw [Finset.disjoint_left]; intro pq h1 h2
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hl | hg <;> (have := (Finset.mem_filter.mp ‹_›).2; rw [heq] at this; omega)
    have hLHS : (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * U p q) = ∑ pq ∈ S_lt, U pq.1 pq.2 := by
      rw [← Fintype.sum_prod_type', hpart, Finset.sum_union hd2, Finset.sum_union hd1]
      have hEq0 : (∑ pq ∈ S_eq, tourEntry (K := K2) (L₅.adj pq.1 pq.2) * U pq.1 pq.2) = 0 :=
        Finset.sum_eq_zero fun pq hpq => by rw [(Finset.mem_filter.mp hpq).2, L₅.irrefl, tourEntry_zero, zero_mul]
      have hGt : (∑ pq ∈ S_gt, tourEntry (K := K2) (L₅.adj pq.1 pq.2) * U pq.1 pq.2) =
          ∑ pq ∈ S_lt, tourEntry (K := K2) (L₅.adj pq.2 pq.1) * U pq.1 pq.2 :=
        Finset.sum_bij (fun pq _ => (pq.2, pq.1))
          (fun pq hpq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpq).2⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun pq hpq => ⟨(pq.2, pq.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpq).2⟩, rfl⟩)
          (fun pq _ => by dsimp only [U]; ring)
      rw [hEq0, add_zero, hGt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun pq hpq => ?_
      have hne : pq.1 ≠ pq.2 := fun h => by have := (Finset.mem_filter.mp hpq).2; rw [h] at this; exact lt_irrefl _ this
      have hc : tourEntry (K := K2) (L₅.adj pq.1 pq.2) + tourEntry (K := K2) (L₅.adj pq.2 pq.1) = 1 := by
        rw [← tourEntry_add, L₅.complete pq.1 pq.2 hne, tourEntry_one]
      calc _ = (tourEntry (K := K2) (L₅.adj pq.1 pq.2) + tourEntry (K := K2) (L₅.adj pq.2 pq.1)) * U pq.1 pq.2 := by ring
        _ = U pq.1 pq.2 := by rw [hc, one_mul]
    have hRHS : (∑ p : R', ∑ q : R', lagWt w5 p * lagWt w5 q * w5 p ^ (k + 2) * w5 q ^ k) = ∑ pq ∈ S_lt, U pq.1 pq.2 := by
      let W : R' → R' → K2 := fun p q => lagWt w5 p * lagWt w5 q * w5 p ^ (k + 2) * w5 q ^ k
      change (∑ p : R', ∑ q : R', W p q) = _
      rw [← Fintype.sum_prod_type', hpart, Finset.sum_union hd2, Finset.sum_union hd1]
      have hEq0 : (∑ pq ∈ S_eq, W pq.1 pq.2) = 0 := by
        have hdiag_eq : (∑ pq ∈ S_eq, W pq.1 pq.2) = (∑ p : R', lagWt w5 p * w5 p ^ (k + 1)) ^ 2 := by
          have h1 : (∑ pq ∈ S_eq, W pq.1 pq.2) = ∑ p : R', (lagWt w5 p * w5 p ^ (k + 1)) ^ 2 :=
            Finset.sum_bij (fun pq _ => pq.1) (fun _ _ => Finset.mem_univ _)
              (fun pq₁ h1 pq₂ h2 heq => Prod.ext heq ((Finset.mem_filter.mp h1).2.symm.trans (heq.trans (Finset.mem_filter.mp h2).2)))
              (fun p _ => ⟨(p, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (fun pq hpq => by
                rw [(Finset.mem_filter.mp hpq).2]; dsimp only [W]
                rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]; ring)
          rw [h1]
          have hsq : ∀ (S : Finset R') (f : R' → K2), (∑ p ∈ S, f p) ^ 2 = ∑ p ∈ S, f p ^ 2 := fun S f => by
            refine Finset.induction_on S (by simp) fun a S ha ih => ?_
            rw [Finset.sum_insert ha, Finset.sum_insert ha, char2_add_sq, ih]
          exact (hsq Finset.univ _).symm
        rw [hdiag_eq, lagWt_sum_pow_zero hw5_inj (by omega), zero_pow (by norm_num : 2 ≠ 0)]
      have hGt : (∑ pq ∈ S_gt, W pq.1 pq.2) = ∑ pq ∈ S_lt, W pq.2 pq.1 :=
        Finset.sum_bij (fun pq _ => (pq.2, pq.1))
          (fun pq hpq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpq).2⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun pq hpq => ⟨(pq.2, pq.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpq).2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hEq0, add_zero, hGt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun pq _ => by dsimp only [W, U]; rw [char2_add_sq, pow_add]; ring
    have hgoal : (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q *
          (w5 p + w5 q) ^ 2 * w5 p ^ k * w5 q ^ k) =
        ∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * U p q :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by dsimp only [U]; ring
    rw [hgoal, hLHS, ← hRHS]
    have hsplit : ∀ p q : R', lagWt w5 p * lagWt w5 q * w5 p ^ (k + 2) * w5 q ^ k =
        (lagWt w5 p * w5 p ^ (k + 2)) * (lagWt w5 q * w5 q ^ k) := fun _ _ => by ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [lagWt_sum_pow_zero hw5_inj (by omega : k + 1 < Fintype.card R'), mul_zero]
  have hT00 : (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2) = 0 := by
    simpa using hT_sym_zero 0 (by omega)
  have hT11 : (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p * w5 q) = 0 := by
    simpa using hT_sym_zero 1 (by omega)
  have hT01_eq : (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 q) =
      ∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p := by
    have hswap : (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 q) =
        ∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj q p) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hswap]
    have hdiff : (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj q p) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p) +
        (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p) = 0 := by
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ p : R',
          (∑ q : R', tourEntry (K := K2) (L₅.adj q p) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p) +
          (∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p) =
          ∑ q : R', lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p := fun p => by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hpq : p = q
        · subst hpq; rw [char2_add_self (w5 p), zero_pow (by norm_num : 2 ≠ 0)]; ring
        · have hc : tourEntry (K := K2) (L₅.adj q p) + tourEntry (K := K2) (L₅.adj p q) = 1 := by
            rw [← tourEntry_add, add_comm, L₅.complete p q hpq, tourEntry_one]
          calc _ = (tourEntry (K := K2) (L₅.adj q p) + tourEntry (K := K2) (L₅.adj p q)) *
                (lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p) := by ring
            _ = _ := by rw [hc, one_mul]
      simp_rw [hinner]
      have hsplit : ∀ p q : R', lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p =
          (lagWt w5 p * w5 p ^ 3) * (lagWt w5 q * w5 q ^ 0) + (lagWt w5 p * w5 p ^ 1) * (lagWt w5 q * w5 q ^ 2) := fun p q => by
        rw [char2_add_sq]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [lagWt_sum_pow_zero hw5_inj (by omega : 0 + 1 < Fintype.card R'),
          lagWt_sum_pow_zero hw5_inj (by omega : 2 + 1 < Fintype.card R')]
      ring
    have := congrArg (· + ∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p) hdiff
    rwa [add_assoc, char2_add_self, add_zero, zero_add] at this
  rw [hT00, hT11, mul_zero, zero_add, hT01_eq]
  have hT01_ne : (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p) ≠ 0 := by
    let f4 : R4 → Reg0 K1 := fun p => 1 + eps0 * C0 (w4 p)
    have hf4_ev : ∀ p : R4, eval0 (f4 p) = 1 := fun p => by
      simp only [f4, map_add, map_one, map_mul, eval0_eps0, eval0_C0, zero_mul, add_zero]
    have hf4_ne : ∀ p : R4, eval0 (f4 p) ≠ 0 := fun p => by rw [hf4_ev]; exact one_ne_zero
    have hp_v4 : ∀ p : R4, w5 p.1 + w5 v₄ = (f4 p : K2) * z⁻¹ := fun p => by
      rw [hw5_R4 p, hw5_v4]
      simp only [f4, Subring.coe_add, Subring.coe_one, Subring.coe_mul, hz_eps]
      calc (C0 (w4 p) : K2) + z⁻¹ = (C0 (w4 p) : K2) * (z * z⁻¹) + z⁻¹ := by rw [mul_inv_cancel₀ hz_ne, mul_one]
        _ = _ := by ring
    let lagReg4 : R4 → Reg0 K1 := fun p => C0 (lagWt w4 p) * invReg0 (f4 p) (hf4_ne p)
    have hlagReg4_ev : ∀ p : R4, eval0 (lagReg4 p) = lagWt w4 p := fun p => by
      simp only [lagReg4, map_mul, eval0_C0, eval0_invReg0, hf4_ev, inv_one, mul_one]
    have hlag5_R4 : ∀ p : R4, lagWt w5 p.1 = (lagReg4 p : K2) * z := fun p => by
      unfold lagWt
      have hv_mem : v₄ ∈ (Finset.univ : Finset R').erase p.1 := Finset.mem_erase.mpr ⟨p.2.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hv_mem]; simp_rw [char2_sub_eq_add]
      have hprod : (∏ r ∈ ((Finset.univ : Finset R').erase p.1).erase v₄, (w5 p.1 + w5 r)) =
          (C0 (∏ q ∈ (Finset.univ : Finset R4).erase p, (w4 p + w4 q)) : K2) := by
        rw [C0_val, map_prod]
        refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
          (fun r hr => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun q hq => ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
          (fun r hr => by rw [hw5_R4 p, hw5_R4 ⟨r, (Finset.mem_erase.mp hr).1⟩, C0_val, C0_val, map_add])
      have hlag0 : (C0 (lagWt w4 p) : K2) = ((C0 (∏ q ∈ (Finset.univ : Finset R4).erase p, (w4 p + w4 q)) : K2))⁻¹ := by
        rw [C0_val, C0_val, lagWt, map_inv₀, map_prod, map_prod]
        congr 1; refine Finset.prod_congr rfl fun q _ => by rw [char2_sub_eq_add]
      rw [hprod, hp_v4 p, mul_inv, mul_inv, inv_inv]
      simp only [lagReg4, Subring.coe_mul, invReg0_val, hlag0]; ring
    let prodF4 : Reg0 K1 := ∏ p : R4, f4 p
    have hprodF4_ev : eval0 prodF4 = 1 := by simp only [prodF4, map_prod, hf4_ev, Finset.prod_const_one]
    let lagRegV4 : Reg0 K1 := invReg0 prodF4 (by rw [hprodF4_ev]; exact one_ne_zero)
    have hlagRegV4_ev : eval0 lagRegV4 = 1 := by simp only [lagRegV4, eval0_invReg0, hprodF4_ev, inv_one]
    have hlag5_v4 : lagWt w5 v₄ = (lagRegV4 : K2) * z ^ 4 := by
      unfold lagWt; simp_rw [char2_sub_eq_add]
      have hprod : (∏ r ∈ (Finset.univ : Finset R').erase v₄, (w5 v₄ + w5 r)) = (prodF4 : K2) * (z ^ 4)⁻¹ := by
        have hbij : (∏ r ∈ (Finset.univ : Finset R').erase v₄, (w5 v₄ + w5 r)) = ∏ p : R4, ((f4 p : K2) * z⁻¹) :=
          Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun p _ => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, rfl⟩)
            (fun r hr => by rw [add_comm]; exact hp_v4 ⟨r, (Finset.mem_erase.mp hr).1⟩)
        rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard4, inv_pow]
        simp only [prodF4, SubmonoidClass.coe_finsetProd]
      rw [hprod, mul_inv, inv_inv]; simp only [lagRegV4, invReg0_val]
    have hteC : ∀ x : ZMod 2, (C0 (tourEntry (K := K1) x) : K2) = tourEntry (K := K2) x := fun x => by
      rw [C0_val, tourEntry_map]
    have hC0_mul : ∀ a b : K1, (C0 (a * b) : K2) = (C0 a : K2) * (C0 b : K2) := fun a b => by
      rw [C0_val, C0_val, C0_val, map_mul]
    have hC0_add : ∀ a b : K1, (C0 (a + b) : K2) = (C0 a : K2) + (C0 b : K2) := fun a b => by
      rw [C0_val, C0_val, C0_val, map_add]
    have hC0_pow : ∀ (a : K1) (k : ℕ), (C0 (a ^ k) : K2) = (C0 a : K2) ^ k := fun a k => by
      rw [C0_val, C0_val, map_pow]
    let R4_reg : Reg0 K1 :=
      (∑ p : R4, ∑ q : R4, C0 (tourEntry (K := K1) (L₅.adj p.1 q.1) * (w4 p + w4 q) ^ 2 * w4 p) * lagReg4 p * lagReg4 q) +
      (eps0 * ∑ p : R4, C0 (tourEntry (K := K1) (L₅.adj p.1 v₄) * w4 p) * lagReg4 p * lagRegV4 * f4 p ^ 2) +
      (∑ q : R4, C0 (tourEntry (K := K1) (L₅.adj v₄ q.1)) * lagRegV4 * lagReg4 q * f4 q ^ 2)
    have hval : (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p) =
        z ^ 2 * (R4_reg : K2) := by
      have hdbl : (∑ p : R', ∑ q : R', tourEntry (K := K2) (L₅.adj p q) * lagWt w5 p * lagWt w5 q * (w5 p + w5 q) ^ 2 * w5 p) =
          (∑ p : R4, ∑ q : R4, tourEntry (K := K2) (L₅.adj p.1 q.1) * lagWt w5 p.1 * lagWt w5 q.1 * (w5 p.1 + w5 q.1) ^ 2 * w5 p.1) +
          (∑ p : R4, tourEntry (K := K2) (L₅.adj p.1 v₄) * lagWt w5 p.1 * lagWt w5 v₄ * (w5 p.1 + w5 v₄) ^ 2 * w5 p.1) +
          (∑ q : R4, tourEntry (K := K2) (L₅.adj v₄ q.1) * lagWt w5 v₄ * lagWt w5 q.1 * (w5 v₄ + w5 q.1) ^ 2 * w5 v₄) := by
        rw [sum_split_a v₄]; simp_rw [sum_split_a v₄, Finset.sum_add_distrib]
        simp only [L₅.irrefl, tourEntry_zero, zero_mul, zero_add]; ring
      rw [hdbl]
      simp only [R4_reg, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
        hz_eps, hC0_mul, hC0_add, hC0_pow, hteC, mul_add]
      have hc1 : z ^ 2 * (∑ p : R4, ∑ q : R4, tourEntry (K := K2) (L₅.adj p.1 q.1) *
            ((C0 (w4 p) : K2) + C0 (w4 q)) ^ 2 * C0 (w4 p) * lagReg4 p * lagReg4 q) =
          ∑ p : R4, ∑ q : R4, tourEntry (K := K2) (L₅.adj p.1 q.1) * lagWt w5 p.1 * lagWt w5 q.1 * (w5 p.1 + w5 q.1) ^ 2 * w5 p.1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [hlag5_R4 p, hlag5_R4 q, hw5_R4 p, hw5_R4 q]; ring
      have hc2 : z ^ 2 * (z * ∑ p : R4, tourEntry (K := K2) (L₅.adj p.1 v₄) * C0 (w4 p) * lagReg4 p * lagRegV4 * (f4 p : K2) ^ 2) =
          ∑ p : R4, tourEntry (K := K2) (L₅.adj p.1 v₄) * lagWt w5 p.1 * lagWt w5 v₄ * (w5 p.1 + w5 v₄) ^ 2 * w5 p.1 := by
        rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [hlag5_R4 p, hlag5_v4, hp_v4 p, hw5_R4 p, mul_pow, inv_pow]
        have hz3 : z * z ^ 4 * (z ^ 2)⁻¹ = z ^ 2 * z := by
          rw [show z * z ^ 4 = (z ^ 2 * z) * z ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hz_ne), mul_one]
        calc _ = (tourEntry (K := K2) (L₅.adj p.1 v₄) * C0 (w4 p) * lagReg4 p * lagRegV4 * (f4 p : K2) ^ 2) * (z ^ 2 * z) := by ring
          _ = _ := by rw [← hz3]; ring
      have hc3 : z ^ 2 * (∑ q : R4, tourEntry (K := K2) (L₅.adj v₄ q.1) * lagRegV4 * lagReg4 q * (f4 q : K2) ^ 2) =
          ∑ q : R4, tourEntry (K := K2) (L₅.adj v₄ q.1) * lagWt w5 v₄ * lagWt w5 q.1 * (w5 v₄ + w5 q.1) ^ 2 * w5 v₄ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [hlag5_v4, hlag5_R4 q, add_comm (w5 v₄) (w5 q.1), hp_v4 q, hw5_v4, mul_pow, inv_pow]
        have hz2 : z ^ 4 * z * (z ^ 2)⁻¹ * z⁻¹ = z ^ 2 := by
          calc z ^ 4 * z * (z ^ 2)⁻¹ * z⁻¹ = z ^ 2 * (z ^ 2 * (z ^ 2)⁻¹) * (z * z⁻¹) := by ring
            _ = z ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hz_ne), mul_inv_cancel₀ hz_ne, mul_one, mul_one]
        calc _ = (tourEntry (K := K2) (L₅.adj v₄ q.1) * lagRegV4 * lagReg4 q * (f4 q : K2) ^ 2) * z ^ 2 := by ring
          _ = (tourEntry (K := K2) (L₅.adj v₄ q.1) * lagRegV4 * lagReg4 q * (f4 q : K2) ^ 2) * (z ^ 4 * z * (z ^ 2)⁻¹ * z⁻¹) := by rw [hz2]
          _ = _ := by ring
      rw [hc1, hc2, hc3]
    rw [hval]
    refine mul_ne_zero (pow_ne_zero 2 hz_ne) fun h0 => ?_
    have hreg0 : R4_reg = 0 := (Reg0 K1).subtype_injective (by simpa using h0)
    have hev := congrArg eval0 hreg0
    simp only [R4_reg, map_zero, map_add, map_mul, map_pow, map_sum, eval0_eps0, zero_mul, add_zero,
      eval0_C0, hlagReg4_ev, hlagRegV4_ev, hf4_ev, one_pow, mul_one, one_mul] at hev
    have heq : (∑ x : R4, ∑ y : R4, tourEntry (K := K1) (L₅.adj x.1 y.1) * (w4 x + w4 y) ^ 2 * w4 x * lagWt w4 x * lagWt w4 y) +
        ∑ x : R4, tourEntry (K := K1) (L₅.adj v₄ x.1) * lagWt w4 x =
        (∑ p : R4, ∑ q : R4, tourEntry (K := K1) (L₅.adj p.1 q.1) * lagWt w4 p * lagWt w4 q * (w4 p + w4 q) ^ 2 * w4 p) +
        ∑ p : R4, tourEntry (K := K1) (L₅.adj v₄ p.1) * lagWt w4 p := by
      congr 1; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [heq] at hev; exact hS4_ne hev
  exact mul_ne_zero hT01_ne hT01_ne

/-- **Top-Left 2×2 Block Non-Vanishing (`det_T2_ne_zero_n5`):**
For ANY 5-element set `R'` and ANY tournament `L₅` on `R'`, there exists a char-2 field `K` and
injective `w : R' → K` such that the `2 × 2` matrix
`T₂(b, d) = ∑_{p, q ∈ R'} L₅.adj p q * lagWt w p * lagWt w q * (w p + w q)^2 * w p^d * w q^b`
has `det ≠ 0`! -/
lemma det_T2_ne_zero_n5 {R' : Type} [Fintype R'] [DecidableEq R']
    (hcard : Fintype.card R' = 5) (L₅ : Tournament R') :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R' → K),
      Function.Injective w ∧
      (Matrix.of fun b d : Fin 2 =>
        ∑ p : R', ∑ q : R', tourEntry (K := K) (L₅.adj p q) * lagWt w p * lagWt w q *
          (w p + w q) ^ 2 * w p ^ d.1 * w q ^ b.1).det ≠ 0 := by
  rcases exists_nonconst_pair_n5 hcard L₅ with ⟨v₃, v₄, hv34, x₀, y₀, hx3, hx4, hy3, hy4, hxy_ne⟩
  let R4 := {p : R' // p ≠ v₄}
  have hcard4 : Fintype.card R4 = 4 := by
    have : Fintype.card R4 = (Finset.univ.erase v₄).card := by rw [Fintype.card_subtype]; congr 1; ext p; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  let v₃' : R4 := ⟨v₃, hv34⟩
  let R3 := {p : R4 // p ≠ v₃'}
  have hcard3 : Fintype.card R3 = 3 := by
    have : Fintype.card R3 = (Finset.univ.erase v₃').card := by rw [Fintype.card_subtype]; congr 1; ext p; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard4]
  let K0 := GenField 3 (ZMod 2)
  let _ : CharP K0 2 := charP_genField_zmod2 3
  let e3 : R3 ≃ Fin 3 := (Fintype.equivFin R3).trans (finCongr hcard3)
  let w3 : R3 → K0 := fun p => genNodes 3 (ZMod 2) (e3 p)
  have hw3 : Function.Injective w3 := (genNodes_injective 3 (ZMod 2)).comp e3.injective
  have hsum3_ne : (∑ p : R3, tourEntry (K := K0) (L₅.adj v₃'.1 p.1.1 + L₅.adj v₄ p.1.1) * lagWt w3 p) ≠ 0 := by
    let g : R3 → ZMod 2 := fun p => L₅.adj v₃'.1 p.1.1 + L₅.adj v₄ p.1.1
    let S1 := Finset.univ.filter fun p : R3 => g p = 1
    let px : R3 := ⟨⟨x₀, hx4⟩, fun h => hx3 (congrArg Subtype.val h)⟩
    let py : R3 := ⟨⟨y₀, hy4⟩, fun h => hy3 (congrArg Subtype.val h)⟩
    have hpxy : g px ≠ g py := hxy_ne
    have hS1_pos : 1 ≤ S1.card := by
      have hne : ∀ a b : ZMod 2, a ≠ b → a = 1 ∨ b = 1 := by decide
      rcases hne _ _ hpxy with h | h
      · exact Finset.card_pos.mpr ⟨px, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      · exact Finset.card_pos.mpr ⟨py, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hS1_lt3 : S1.card < 3 := by
      have hne : ∀ a b : ZMod 2, a ≠ b → a = 0 ∨ b = 0 := by decide
      have hex0 : ∃ z : R3, z ∉ S1 := by
        rcases hne _ _ hpxy with h | h
        · exact ⟨px, by simp [S1, h]⟩
        · exact ⟨py, by simp [S1, h]⟩
      rcases hex0 with ⟨z, hz⟩
      have hsub : S1 ⊆ Finset.univ.erase z := fun p hp => Finset.mem_erase.mpr ⟨fun h => hz (h ▸ hp), Finset.mem_univ _⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard3] at hle; omega
    have hrew : (∑ p : R3, tourEntry (K := K0) (g p) * lagWt w3 p) = ∑ p ∈ S1, lagWt w3 p := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : R3 => g p = 1)]
      have h1 : (∑ p ∈ S1, tourEntry (K := K0) (g p) * lagWt w3 p) = ∑ p ∈ S1, lagWt w3 p :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2, tourEntry_one, one_mul]
      have h2 : (∑ p ∈ Finset.univ.filter (fun p : R3 => ¬ g p = 1), tourEntry (K := K0) (g p) * lagWt w3 p) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have h0 : g p = 0 := by
            have hz : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
            exact hz _ (Finset.mem_filter.mp hp).2
          rw [h0, tourEntry_zero, zero_mul]
      rw [h1, h2, add_zero]
    rw [hrew]
    have h12 : S1.card = 1 ∨ S1.card = 2 := by omega
    rcases h12 with h1 | h2
    · rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
      rw [hp, Finset.sum_singleton]; exact lagWt_ne_zero hw3 p
    · have hSc : (Finset.univ \ S1).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hcard3, h2]
      rcases Finset.card_eq_one.mp hSc with ⟨p, hp⟩
      have htot : (∑ q ∈ S1, lagWt w3 q) + (∑ q ∈ Finset.univ \ S1, lagWt w3 q) = 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        simpa using lagWt_sum_pow_zero hw3 (by omega : 0 + 1 < Fintype.card R3)
      have heq : (∑ q ∈ S1, lagWt w3 q) = lagWt w3 p := by
        have := congrArg (· + ∑ q ∈ Finset.univ \ S1, lagWt w3 q) htot
        rw [add_assoc, char2_add_self, add_zero, zero_add, hp, Finset.sum_singleton] at this
        exact this
      rw [heq]; exact lagWt_ne_zero hw3 p
  rcases n5_S4_step L₅ v₄ v₃' hcard3 hw3 hsum3_ne with ⟨w4, hw4_inj, hS4_ne⟩
  rcases n5_T2_step hcard L₅ v₄ hw4_inj hS4_ne with ⟨w5, hw5_inj, hT2_ne⟩
  exact ⟨RatFunc (RatFunc K0), inferInstance, inferInstance, w5, hw5_inj, hT2_ne⟩

/-- Explicit `Fin 2 ⊕ Fin 2 ≃ Fin 4` avoiding `Fin.castAdd`/`Fin.natAdd` reduction friction. -/
private def e4Split : (Fin 2 ⊕ Fin 2) ≃ Fin 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr 0 => 2
    | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
  left_inv x := by rcases x with a | a <;> fin_cases a <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- The intermediate `4 × 4` matrix `M4_6(L, v₆, w6)` obtained after sending `w v₆ → ∞`. -/
private noncomputable def M4_6_mat {K : Type*} [Field K]
    (L : Tournament (Fin 7)) (v₆ : Fin 7) (w6 : {x : Fin 7 // x ≠ v₆} → K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun r c =>
    let ab := n7RowExp r; let cd := n7ColExp c
    (∑ p : {x : Fin 7 // x ≠ v₆}, ∑ q : {x : Fin 7 // x ≠ v₆},
      tourEntry (K := K) (L.adj p.1 q.1) * lagWt w6 p * lagWt w6 q * (w6 p + w6 q) ^ 2 *
        w6 p ^ (ab.1.1 + cd.2.1) * w6 q ^ (ab.2.1 + cd.1.1)) +
    (if ab.2.1 + cd.1.1 = 3 then
      ∑ p : {x : Fin 7 // x ≠ v₆}, tourEntry (K := K) (L.adj p.1 v₆) * lagWt w6 p * w6 p ^ (ab.1.1 + cd.2.1)
    else 0)

/-- Step 2 of `N = 7`: sending `w6 v₅' = u⁻¹` produces `w6 : R6 → RatFunc K0` with `det (M4_6_mat L v₆ w6) ≠ 0`! -/
private lemma n7_M4_6_step {K0 : Type} [Field K0] [CharP K0 2]
    (L : Tournament (Fin 7)) (v₆ : Fin 7) (v₅' : {x : Fin 7 // x ≠ v₆})
    (w5 : {x : {x : Fin 7 // x ≠ v₆} // x ≠ v₅'} → K0) (hw5 : Function.Injective w5)
    (hT2_ne : (Matrix.of fun b d : Fin 2 =>
        ∑ p : {x : {x : Fin 7 // x ≠ v₆} // x ≠ v₅'}, ∑ q : {x : {x : Fin 7 // x ≠ v₆} // x ≠ v₅'},
          tourEntry (K := K0) (L.adj p.1.1 q.1.1) * lagWt w5 p * lagWt w5 q *
            (w5 p + w5 q) ^ 2 * w5 p ^ d.1 * w5 q ^ b.1).det ≠ 0)
    (hH2_ne : (Matrix.of fun i j : Fin 2 =>
        ∑ x : {x : {x : Fin 7 // x ≠ v₆} // x ≠ v₅'},
          tourEntry (K := K0) (L.adj x.1.1 v₅'.1 + L.adj x.1.1 v₆) * lagWt w5 x * w5 x ^ (i.1 + j.1)).det ≠ 0) :
    ∃ (w6 : {x : Fin 7 // x ≠ v₆} → RatFunc K0), Function.Injective w6 ∧ (M4_6_mat L v₆ w6).det ≠ 0 := by
  let R6 := {x : Fin 7 // x ≠ v₆}
  have hcard6 : Fintype.card R6 = 6 := by
    have : Fintype.card R6 = (Finset.univ.erase v₆).card := by rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let R5 := {x : R6 // x ≠ v₅'}
  have hcard5 : Fintype.card R5 = 5 := by
    have : Fintype.card R5 = (Finset.univ.erase v₅').card := by rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard6]
  let K1 := RatFunc K0
  let u : K1 := RatFunc.X
  have hu_eps : (eps0 (K := K0) : K1) = u := eps0_val
  have hu_ne : u ≠ 0 := by rw [← hu_eps]; exact eps0_ne_zero
  let w6 : R6 → K1 := fun p => if hp : p = v₅' then u⁻¹ else C0 (w5 ⟨p, hp⟩)
  have hw6_v5 : w6 v₅' = u⁻¹ := by simp [w6]
  have hw6_R5 : ∀ p : R5, w6 p.1 = C0 (w5 p) := fun p => by simp [w6, p.2]
  have hw6_inj : Function.Injective w6 := by
    intro a b hab
    by_cases ha : a = v₅' <;> by_cases hb : b = v₅'
    · rw [ha, hb]
    · rw [ha, hw6_v5, hw6_R5 ⟨b, hb⟩] at hab
      have h1 : (eps0 * C0 (w5 ⟨b, hb⟩) : Reg0 K0) = 1 :=
        Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one, hu_eps, ← hab, mul_inv_cancel₀ hu_ne])
      have := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_eps0, zero_mul] at this
      exact absurd this zero_ne_one
    · rw [hb, hw6_v5, hw6_R5 ⟨a, ha⟩] at hab
      have h1 : (eps0 * C0 (w5 ⟨a, ha⟩) : Reg0 K0) = 1 :=
        Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one, hu_eps, hab, mul_inv_cancel₀ hu_ne])
      have := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_eps0, zero_mul] at this
      exact absurd this zero_ne_one
    · rw [hw6_R5 ⟨a, ha⟩, hw6_R5 ⟨b, hb⟩] at hab
      have hev := congrArg eval0 (Subtype.ext hab : C0 (w5 ⟨a, ha⟩) = C0 (w5 ⟨b, hb⟩))
      simp only [eval0_C0] at hev; exact congrArg Subtype.val (hw5 hev)
  refine ⟨w6, hw6_inj, ?_⟩
  let f_u : R5 → Reg0 K0 := fun p => 1 + eps0 * C0 (w5 p)
  have hfu_ev : ∀ p : R5, eval0 (f_u p) = 1 := fun p => by
    simp only [f_u, map_add, map_one, map_mul, eval0_eps0, eval0_C0, zero_mul, add_zero]
  have hfu_ne : ∀ p : R5, eval0 (f_u p) ≠ 0 := fun p => by rw [hfu_ev]; exact one_ne_zero
  have hp_v5 : ∀ p : R5, w6 p.1 + w6 v₅' = (f_u p : K1) * u⁻¹ := fun p => by
    rw [hw6_R5 p, hw6_v5]
    simp only [f_u, Subring.coe_add, Subring.coe_one, Subring.coe_mul, hu_eps]
    calc (C0 (w5 p) : K1) + u⁻¹ = (C0 (w5 p) : K1) * (u * u⁻¹) + u⁻¹ := by rw [mul_inv_cancel₀ hu_ne, mul_one]
      _ = _ := by ring
  let lagReg5 : R5 → Reg0 K0 := fun p => C0 (lagWt w5 p) * invReg0 (f_u p) (hfu_ne p)
  have hlagReg5_ev : ∀ p : R5, eval0 (lagReg5 p) = lagWt w5 p := fun p => by
    simp only [lagReg5, map_mul, eval0_C0, eval0_invReg0, hfu_ev, inv_one, mul_one]
  have hlag6_R5 : ∀ p : R5, lagWt w6 p.1 = (lagReg5 p : K1) * u := fun p => by
    unfold lagWt
    have hv_mem : v₅' ∈ (Finset.univ : Finset R6).erase p.1 := Finset.mem_erase.mpr ⟨p.2.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hv_mem]; simp_rw [char2_sub_eq_add]
    have hprod : (∏ r ∈ ((Finset.univ : Finset R6).erase p.1).erase v₅', (w6 p.1 + w6 r)) =
        (C0 (∏ q ∈ (Finset.univ : Finset R5).erase p, (w5 p + w5 q)) : K1) := by
      rw [C0_val, map_prod]
      refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
        (fun r hr => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun q hq => ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
        (fun r hr => by rw [hw6_R5 p, hw6_R5 ⟨r, (Finset.mem_erase.mp hr).1⟩, C0_val, C0_val, map_add])
    have hlag0 : (C0 (lagWt w5 p) : K1) = ((C0 (∏ q ∈ (Finset.univ : Finset R5).erase p, (w5 p + w5 q)) : K1))⁻¹ := by
      rw [C0_val, C0_val, lagWt, map_inv₀, map_prod, map_prod]
      congr 1; refine Finset.prod_congr rfl fun q _ => by rw [char2_sub_eq_add]
    rw [hprod, hp_v5 p, mul_inv, mul_inv, inv_inv]
    simp only [lagReg5, Subring.coe_mul, invReg0_val, hlag0]; ring
  let prodF5 : Reg0 K0 := ∏ p : R5, f_u p
  have hprodF5_ev : eval0 prodF5 = 1 := by simp only [prodF5, map_prod, hfu_ev, Finset.prod_const_one]
  let lagRegV5 : Reg0 K0 := invReg0 prodF5 (by rw [hprodF5_ev]; exact one_ne_zero)
  have hlagRegV5_ev : eval0 lagRegV5 = 1 := by simp only [lagRegV5, eval0_invReg0, hprodF5_ev, inv_one]
  have hlag6_v5 : lagWt w6 v₅' = (lagRegV5 : K1) * u ^ 5 := by
    unfold lagWt; simp_rw [char2_sub_eq_add]
    have hprod : (∏ r ∈ (Finset.univ : Finset R6).erase v₅', (w6 v₅' + w6 r)) = (prodF5 : K1) * (u ^ 5)⁻¹ := by
      have hbij : (∏ r ∈ (Finset.univ : Finset R6).erase v₅', (w6 v₅' + w6 r)) = ∏ p : R5, ((f_u p : K1) * u⁻¹) :=
        Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun p _ => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, rfl⟩)
          (fun r hr => by rw [add_comm]; exact hp_v5 ⟨r, (Finset.mem_erase.mp hr).1⟩)
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard5, inv_pow]
      simp only [prodF5, SubmonoidClass.coe_finsetProd]
    rw [hprod, mul_inv, inv_inv]; simp only [lagRegV5, invReg0_val]
  have hteC : ∀ z : ZMod 2, (C0 (tourEntry (K := K0) z) : K1) = tourEntry (K := K1) z := fun z => by
    rw [C0_val, tourEntry_map]
  have hC0_mul : ∀ a b : K0, (C0 (a * b) : K1) = (C0 a : K1) * (C0 b : K1) := fun a b => by
    rw [C0_val, C0_val, C0_val, map_mul]
  have hC0_add : ∀ a b : K0, (C0 (a + b) : K1) = (C0 a : K1) + (C0 b : K1) := fun a b => by
    rw [C0_val, C0_val, C0_val, map_add]
  have hC0_pow : ∀ (a : K0) (k : ℕ), (C0 (a ^ k) : K1) = (C0 a : K1) ^ k := fun a k => by
    rw [C0_val, C0_val, map_pow]
  have hu_sub : ∀ a b : ℕ, b ≤ a → u ^ a * (u ^ b)⁻¹ = u ^ (a - b) := fun a b hba => by
    have hsp : u ^ a = u ^ (a - b) * u ^ b := by rw [← pow_add]; congr 1; omega
    rw [hsp, mul_assoc, mul_inv_cancel₀ (pow_ne_zero b hu_ne), mul_one]
  let rowExp : Fin 4 → ℕ := fun r => if r.1 < 2 then 2 else 1
  let D_L : Matrix (Fin 4) (Fin 4) K1 := Matrix.diagonal fun r => (u ^ rowExp r)⁻¹
  let A_reg : Matrix (Fin 4) (Fin 4) (Reg0 K0) := Matrix.of fun r c =>
    let ab := n7RowExp r; let cd := n7ColExp c
    let eR := rowExp r
    (eps0 ^ (2 - eR) * ∑ p : R5, ∑ q : R5, C0 (tourEntry (K := K0) (L.adj p.1.1 q.1.1) * (w5 p + w5 q) ^ 2 *
      w5 p ^ (ab.1.1 + cd.2.1) * w5 q ^ (ab.2.1 + cd.1.1)) * lagReg5 p * lagReg5 q) +
    (eps0 ^ (4 - (ab.2.1 + cd.1.1) - eR) * ∑ p : R5, C0 (tourEntry (K := K0) (L.adj p.1.1 v₅'.1) * w5 p ^ (ab.1.1 + cd.2.1)) * lagReg5 p * lagRegV5 * f_u p ^ 2) +
    (eps0 ^ (4 - (ab.1.1 + cd.2.1) - eR) * ∑ q : R5, C0 (tourEntry (K := K0) (L.adj v₅'.1 q.1.1) * w5 q ^ (ab.2.1 + cd.1.1)) * lagRegV5 * lagReg5 q * f_u q ^ 2) +
    (if ab.2.1 + cd.1.1 = 3 then
      eps0 ^ (5 - (ab.1.1 + cd.2.1) - eR) * C0 (tourEntry (K := K0) (L.adj v₅'.1 v₆)) * lagRegV5 +
      eps0 ^ (1 - eR) * ∑ p : R5, C0 (tourEntry (K := K0) (L.adj p.1.1 v₆) * w5 p ^ (ab.1.1 + cd.2.1)) * lagReg5 p
    else 0)
  have hscaled : D_L * M4_6_mat L v₆ w6 * 1 = A_reg.map (Reg0 K0).subtype := by
    rw [Matrix.mul_one]
    ext r c
    rw [Matrix.diagonal_mul]
    have hbounds : (n7RowExp r).1.1 + (n7ColExp c).2.1 + rowExp r ≤ 4 ∧
        (n7RowExp r).2.1 + (n7ColExp c).1.1 + rowExp r ≤ 4 ∧
        rowExp r ≤ 2 ∧
        ((n7RowExp r).2.1 + (n7ColExp c).1.1 = 3 → rowExp r = 1) := by
      fin_cases r <;> fin_cases c <;> simp [n7RowExp, n7ColExp, rowExp]
    simp only [M4_6_mat, A_reg, Matrix.map_apply, Matrix.of_apply, Subring.coe_subtype, Subring.coe_add, Subring.coe_mul,
      SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum, hu_eps, hC0_mul, hC0_add, hC0_pow, hteC]
    have hdbl : (∑ p : R6, ∑ q : R6, tourEntry (K := K1) (L.adj p.1 q.1) * lagWt w6 p * lagWt w6 q * (w6 p + w6 q) ^ 2 *
          w6 p ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w6 q ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) =
        (∑ p : R5, ∑ q : R5, tourEntry (K := K1) (L.adj p.1.1 q.1.1) * lagWt w6 p.1 * lagWt w6 q.1 * (w6 p.1 + w6 q.1) ^ 2 *
          w6 p.1 ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w6 q.1 ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) +
        (∑ p : R5, tourEntry (K := K1) (L.adj p.1.1 v₅'.1) * lagWt w6 p.1 * lagWt w6 v₅' * (w6 p.1 + w6 v₅') ^ 2 *
          w6 p.1 ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w6 v₅' ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) +
        (∑ q : R5, tourEntry (K := K1) (L.adj v₅'.1 q.1.1) * lagWt w6 v₅' * lagWt w6 q.1 * (w6 v₅' + w6 q.1) ^ 2 *
          w6 v₅' ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w6 q.1 ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) := by
      rw [sum_split_a v₅']
      have h1 : (∑ q : R6, tourEntry (K := K1) (L.adj v₅'.1 q.1) * lagWt w6 v₅' * lagWt w6 q * (w6 v₅' + w6 q) ^ 2 *
            w6 v₅' ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w6 q ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) =
          tourEntry (K := K1) (L.adj v₅'.1 v₅'.1) * lagWt w6 v₅' * lagWt w6 v₅' * (w6 v₅' + w6 v₅') ^ 2 *
            w6 v₅' ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w6 v₅' ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1) +
          ∑ q : R5, tourEntry (K := K1) (L.adj v₅'.1 q.1.1) * lagWt w6 v₅' * lagWt w6 q.1 * (w6 v₅' + w6 q.1) ^ 2 *
            w6 v₅' ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w6 q.1 ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1) :=
        sum_split_a v₅' _
      have h2 : (∑ p : R5, ∑ q : R6, tourEntry (K := K1) (L.adj p.1.1 q.1) * lagWt w6 p.1 * lagWt w6 q * (w6 p.1 + w6 q) ^ 2 *
            w6 p.1 ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w6 q ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) =
          (∑ p : R5, tourEntry (K := K1) (L.adj p.1.1 v₅'.1) * lagWt w6 p.1 * lagWt w6 v₅' * (w6 p.1 + w6 v₅') ^ 2 *
            w6 p.1 ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w6 v₅' ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) +
          ∑ p : R5, ∑ q : R5, tourEntry (K := K1) (L.adj p.1.1 q.1.1) * lagWt w6 p.1 * lagWt w6 q.1 * (w6 p.1 + w6 q.1) ^ 2 *
            w6 p.1 ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w6 q.1 ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => sum_split_a v₅' _
      rw [h1, h2, L.irrefl, tourEntry_zero]; ring
    rw [hdbl, mul_add, mul_add, mul_add]
    congr 1
    · congr 1
      · congr 1
        · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [hlag6_R5 p, hlag6_R5 q, hw6_R5 p, hw6_R5 q]
          have hu_eq : (u ^ rowExp r)⁻¹ * (u * u) = u ^ (2 - rowExp r) := by
            rw [mul_comm, ← sq]; exact hu_sub 2 (rowExp r) hbounds.2.2.1
          calc _ = (tourEntry (K := K1) (L.adj p.1.1 q.1.1) * ((C0 (w5 p) : K1) + C0 (w5 q)) ^ 2 *
                (C0 (w5 p)) ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * (C0 (w5 q)) ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1) *
                lagReg5 p * lagReg5 q) * ((u ^ rowExp r)⁻¹ * (u * u)) := by ring
            _ = _ := by rw [hu_eq]; ring
        · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [hlag6_R5 p, hlag6_v5, hp_v5 p, hw6_R5 p, hw6_v5, mul_pow, inv_pow, inv_pow]
          have hu_eq : (u ^ rowExp r)⁻¹ * u * u ^ 5 * (u ^ 2)⁻¹ * (u ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1))⁻¹ =
              u ^ (4 - ((n7RowExp r).2.1 + (n7ColExp c).1.1) - rowExp r) := by
            have hinv : (u ^ rowExp r)⁻¹ * (u ^ 2)⁻¹ * (u ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1))⁻¹ =
                (u ^ (rowExp r + 2 + ((n7RowExp r).2.1 + (n7ColExp c).1.1)))⁻¹ := by
              rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
            calc _ = (u * u ^ 5) * ((u ^ rowExp r)⁻¹ * (u ^ 2)⁻¹ * (u ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1))⁻¹) := by ring
              _ = u ^ 6 * (u ^ (rowExp r + 2 + ((n7RowExp r).2.1 + (n7ColExp c).1.1)))⁻¹ := by rw [← pow_succ', hinv]
              _ = u ^ (6 - (rowExp r + 2 + ((n7RowExp r).2.1 + (n7ColExp c).1.1))) := hu_sub _ _ (by omega)
              _ = _ := by congr 1; omega
          calc _ = (tourEntry (K := K1) (L.adj p.1.1 v₅'.1) * (C0 (w5 p) : K1) ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) *
                lagReg5 p * lagRegV5 * (f_u p : K1) ^ 2) *
                ((u ^ rowExp r)⁻¹ * u * u ^ 5 * (u ^ 2)⁻¹ * (u ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1))⁻¹) := by ring
            _ = _ := by rw [hu_eq]; ring
      · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [hlag6_v5, hlag6_R5 q, add_comm (w6 v₅') (w6 q.1), hp_v5 q, hw6_v5, hw6_R5 q, mul_pow, inv_pow, inv_pow]
        have hu_eq : (u ^ rowExp r)⁻¹ * u ^ 5 * u * (u ^ 2)⁻¹ * (u ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹ =
            u ^ (4 - ((n7RowExp r).1.1 + (n7ColExp c).2.1) - rowExp r) := by
          have hinv : (u ^ rowExp r)⁻¹ * (u ^ 2)⁻¹ * (u ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹ =
              (u ^ (rowExp r + 2 + ((n7RowExp r).1.1 + (n7ColExp c).2.1)))⁻¹ := by
            rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
          calc _ = (u ^ 5 * u) * ((u ^ rowExp r)⁻¹ * (u ^ 2)⁻¹ * (u ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹) := by ring
            _ = u ^ 6 * (u ^ (rowExp r + 2 + ((n7RowExp r).1.1 + (n7ColExp c).2.1)))⁻¹ := by rw [← pow_succ, hinv]
            _ = u ^ (6 - (rowExp r + 2 + ((n7RowExp r).1.1 + (n7ColExp c).2.1))) := hu_sub _ _ (by omega)
            _ = _ := by congr 1; omega
        calc _ = (tourEntry (K := K1) (L.adj v₅'.1 q.1.1) * (C0 (w5 q) : K1) ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1) *
              lagRegV5 * lagReg5 q * (f_u q : K1) ^ 2) *
              ((u ^ rowExp r)⁻¹ * u ^ 5 * u * (u ^ 2)⁻¹ * (u ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹) := by ring
          _ = _ := by rw [hu_eq]; ring
    · by_cases h3 : (n7RowExp r).2.1 + (n7ColExp c).1.1 = 3
      · have heR1 : rowExp r = 1 := hbounds.2.2.2 h3
        simp only [h3, ↓reduceIte, heR1, pow_one, Nat.sub_self, pow_zero, one_mul, Subring.coe_add, Subring.coe_mul,
          SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum, hu_eps, hC0_mul, hC0_pow, hteC]
        rw [sum_split_a v₅', mul_add, Finset.mul_sum]
        congr 1
        · rw [hlag6_v5, hw6_v5, inv_pow]
          have hu_eq : u⁻¹ * u ^ 5 * (u ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹ =
              u ^ (5 - ((n7RowExp r).1.1 + (n7ColExp c).2.1) - 1) := by
            have hinv : u⁻¹ * (u ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹ =
                (u ^ (1 + ((n7RowExp r).1.1 + (n7ColExp c).2.1)))⁻¹ := by
              rw [add_comm 1, pow_succ', mul_inv]
            calc _ = u ^ 5 * (u⁻¹ * (u ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹) := by ring
              _ = u ^ 5 * (u ^ (1 + ((n7RowExp r).1.1 + (n7ColExp c).2.1)))⁻¹ := by rw [hinv]
              _ = u ^ (5 - (1 + ((n7RowExp r).1.1 + (n7ColExp c).2.1))) := hu_sub _ _ (by omega)
              _ = _ := by congr 1; omega
          calc _ = (tourEntry (K := K1) (L.adj v₅'.1 v₆) * (lagRegV5 : K1)) *
                (u⁻¹ * u ^ 5 * (u ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹) := by ring
            _ = _ := by rw [hu_eq]; ring
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [hlag6_R5 p, hw6_R5 p]
          calc _ = (u⁻¹ * u) * (tourEntry (K := K1) (L.adj p.1.1 v₆) * (C0 (w5 p) : K1) ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * lagReg5 p) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hu_ne, one_mul]
      · simp [h3]
  refine det_ne_zero_of_scaled_reg0 (M4_6_mat L v₆ w6) D_L 1 A_reg hscaled ?_
  have hblk : (A_reg.map eval0).reindex e4Split.symm e4Split.symm =
      Matrix.fromBlocks
        (Matrix.of fun b d : Fin 2 =>
          ∑ p : R5, ∑ q : R5, tourEntry (K := K0) (L.adj p.1.1 q.1.1) * lagWt w5 p * lagWt w5 q *
            (w5 p + w5 q) ^ 2 * w5 p ^ d.1 * w5 q ^ b.1)
        (Matrix.of fun r c : Fin 2 => (A_reg.map eval0) (e4Split (Sum.inl r)) (e4Split (Sum.inr c)))
        0
        (Matrix.of fun i j : Fin 2 =>
          ∑ x : R5, tourEntry (K := K0) (L.adj x.1.1 v₅'.1 + L.adj x.1.1 v₆) * lagWt w5 x * w5 x ^ (i.1 + j.1)) := by
    ext x y
    rcases x with r | r <;> rcases y with c | c
    · fin_cases r <;> fin_cases c <;>
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e4Split, Equiv.coe_fn_mk,
          Matrix.fromBlocks_apply₁₁, Matrix.map_apply, A_reg, Matrix.of_apply, n7RowExp, n7ColExp, rowExp,
          map_add, map_mul, map_pow, map_sum, eval0_eps0, eval0_C0, hlagReg5_ev, hlagRegV5_ev, hfu_ev,
          Fin.val_zero, Fin.val_one]
        norm_num
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    · rfl
    · fin_cases r <;> fin_cases c <;>
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e4Split, Equiv.coe_fn_mk,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.map_apply, A_reg, Matrix.of_apply, n7RowExp,
          n7ColExp, rowExp, map_add, map_mul, map_pow, map_sum, eval0_eps0]
        norm_num
    · fin_cases r <;> fin_cases c <;>
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e4Split, Equiv.coe_fn_mk,
          Matrix.fromBlocks_apply₂₂, Matrix.map_apply, A_reg, Matrix.of_apply, n7RowExp, n7ColExp, rowExp,
          map_add, map_mul, map_pow, map_sum, eval0_eps0, eval0_C0, hlagReg5_ev, hlagRegV5_ev, hfu_ev,
          Fin.val_zero, Fin.val_one]
        norm_num
        simp only [map_add, map_mul, map_pow, map_sum, eval0_eps0, eval0_C0, hlagReg5_ev, hlagRegV5_ev, hfu_ev,
          zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
          zero_mul, zero_add, add_zero, one_mul, mul_one, pow_zero, pow_one]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by rw [tourEntry_add]; ring
  rw [← Matrix.det_reindex_self e4Split.symm, hblk, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hT2_ne hH2_ne

/-- Step 3 of `N = 7`: sending `w7 v₆ = t⁻¹` lifts `det (M4_6_mat L v₆ w6) ≠ 0` to `det (M4_n7 L w7) ≠ 0`! -/
private lemma n7_M4_7_step {K1 : Type} [Field K1] [CharP K1 2]
    (L : Tournament (Fin 7)) (v₆ : Fin 7)
    (w6 : {x : Fin 7 // x ≠ v₆} → K1) (hw6_inj : Function.Injective w6)
    (hM4_6_ne : (M4_6_mat L v₆ w6).det ≠ 0) :
    ∃ (w7 : Fin 7 → RatFunc K1), Function.Injective w7 ∧ (M4_n7 L w7).det ≠ 0 := by
  let R6 := {x : Fin 7 // x ≠ v₆}
  have hcard6 : Fintype.card R6 = 6 := by
    have : Fintype.card R6 = (Finset.univ.erase v₆).card := by rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let K2 := RatFunc K1
  let t : K2 := RatFunc.X
  have ht_eps : (eps0 (K := K1) : K2) = t := eps0_val
  have ht_ne : t ≠ 0 := by rw [← ht_eps]; exact eps0_ne_zero
  let w7 : Fin 7 → K2 := fun p => if hp : p = v₆ then t⁻¹ else C0 (w6 ⟨p, hp⟩)
  have hw7_v6 : w7 v₆ = t⁻¹ := by simp [w7]
  have hw7_R6 : ∀ p : R6, w7 p.1 = C0 (w6 p) := fun p => by simp [w7, p.2]
  have hw7_inj : Function.Injective w7 := by
    intro a b hab
    by_cases ha : a = v₆ <;> by_cases hb : b = v₆
    · rw [ha, hb]
    · rw [ha, hw7_v6, hw7_R6 ⟨b, hb⟩] at hab
      have h1 : (eps0 * C0 (w6 ⟨b, hb⟩) : Reg0 K1) = 1 :=
        Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one, ht_eps, ← hab, mul_inv_cancel₀ ht_ne])
      have := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_eps0, zero_mul] at this
      exact absurd this zero_ne_one
    · rw [hb, hw7_v6, hw7_R6 ⟨a, ha⟩] at hab
      have h1 : (eps0 * C0 (w6 ⟨a, ha⟩) : Reg0 K1) = 1 :=
        Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one, ht_eps, hab, mul_inv_cancel₀ ht_ne])
      have := congrArg eval0 h1
      simp only [map_mul, map_one, eval0_eps0, zero_mul] at this
      exact absurd this zero_ne_one
    · rw [hw7_R6 ⟨a, ha⟩, hw7_R6 ⟨b, hb⟩] at hab
      have hev := congrArg eval0 (Subtype.ext hab : C0 (w6 ⟨a, ha⟩) = C0 (w6 ⟨b, hb⟩))
      simp only [eval0_C0] at hev; exact congrArg Subtype.val (hw6_inj hev)
  refine ⟨w7, hw7_inj, ?_⟩
  let f_t : R6 → Reg0 K1 := fun p => 1 + eps0 * C0 (w6 p)
  have hft_ev : ∀ p : R6, eval0 (f_t p) = 1 := fun p => by
    simp only [f_t, map_add, map_one, map_mul, eval0_eps0, eval0_C0, zero_mul, add_zero]
  have hft_ne : ∀ p : R6, eval0 (f_t p) ≠ 0 := fun p => by rw [hft_ev]; exact one_ne_zero
  have hp_v6 : ∀ p : R6, w7 p.1 + w7 v₆ = (f_t p : K2) * t⁻¹ := fun p => by
    rw [hw7_R6 p, hw7_v6]
    simp only [f_t, Subring.coe_add, Subring.coe_one, Subring.coe_mul, ht_eps]
    calc (C0 (w6 p) : K2) + t⁻¹ = (C0 (w6 p) : K2) * (t * t⁻¹) + t⁻¹ := by rw [mul_inv_cancel₀ ht_ne, mul_one]
      _ = _ := by ring
  let lagReg6 : R6 → Reg0 K1 := fun p => C0 (lagWt w6 p) * invReg0 (f_t p) (hft_ne p)
  have hlagReg6_ev : ∀ p : R6, eval0 (lagReg6 p) = lagWt w6 p := fun p => by
    simp only [lagReg6, map_mul, eval0_C0, eval0_invReg0, hft_ev, inv_one, mul_one]
  have hlag7_R6 : ∀ p : R6, lagWt w7 p.1 = (lagReg6 p : K2) * t := fun p => by
    unfold lagWt
    have hv_mem : v₆ ∈ (Finset.univ : Finset (Fin 7)).erase p.1 := Finset.mem_erase.mpr ⟨p.2.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hv_mem]; simp_rw [char2_sub_eq_add]
    have hprod : (∏ r ∈ ((Finset.univ : Finset (Fin 7)).erase p.1).erase v₆, (w7 p.1 + w7 r)) =
        (C0 (∏ q ∈ (Finset.univ : Finset R6).erase p, (w6 p + w6 q)) : K2) := by
      rw [C0_val, map_prod]
      refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
        (fun r hr => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun q hq => ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
        (fun r hr => by rw [hw7_R6 p, hw7_R6 ⟨r, (Finset.mem_erase.mp hr).1⟩, C0_val, C0_val, map_add])
    have hlag0 : (C0 (lagWt w6 p) : K2) = ((C0 (∏ q ∈ (Finset.univ : Finset R6).erase p, (w6 p + w6 q)) : K2))⁻¹ := by
      rw [C0_val, C0_val, lagWt, map_inv₀, map_prod, map_prod]
      congr 1; refine Finset.prod_congr rfl fun q _ => by rw [char2_sub_eq_add]
    rw [hprod, hp_v6 p, mul_inv, mul_inv, inv_inv]
    simp only [lagReg6, Subring.coe_mul, invReg0_val, hlag0]; ring
  let prodF6 : Reg0 K1 := ∏ p : R6, f_t p
  have hprodF6_ev : eval0 prodF6 = 1 := by simp only [prodF6, map_prod, hft_ev, Finset.prod_const_one]
  let lagRegV6 : Reg0 K1 := invReg0 prodF6 (by rw [hprodF6_ev]; exact one_ne_zero)
  have hlagRegV6_ev : eval0 lagRegV6 = 1 := by simp only [lagRegV6, eval0_invReg0, hprodF6_ev, inv_one]
  have hlag7_v6 : lagWt w7 v₆ = (lagRegV6 : K2) * t ^ 6 := by
    unfold lagWt; simp_rw [char2_sub_eq_add]
    have hprod : (∏ r ∈ (Finset.univ : Finset (Fin 7)).erase v₆, (w7 v₆ + w7 r)) = (prodF6 : K2) * (t ^ 6)⁻¹ := by
      have hbij : (∏ r ∈ (Finset.univ : Finset (Fin 7)).erase v₆, (w7 v₆ + w7 r)) = ∏ p : R6, ((f_t p : K2) * t⁻¹) :=
        Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun p _ => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, rfl⟩)
          (fun r hr => by rw [add_comm]; exact hp_v6 ⟨r, (Finset.mem_erase.mp hr).1⟩)
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard6, inv_pow]
      simp only [prodF6, SubmonoidClass.coe_finsetProd]
    rw [hprod, mul_inv, inv_inv]; simp only [lagRegV6, invReg0_val]
  have hteC : ∀ z : ZMod 2, (C0 (tourEntry (K := K1) z) : K2) = tourEntry (K := K2) z := fun z => by
    rw [C0_val, tourEntry_map]
  have hC0_mul : ∀ a b : K1, (C0 (a * b) : K2) = (C0 a : K2) * (C0 b : K2) := fun a b => by
    rw [C0_val, C0_val, C0_val, map_mul]
  have hC0_add : ∀ a b : K1, (C0 (a + b) : K2) = (C0 a : K2) + (C0 b : K2) := fun a b => by
    rw [C0_val, C0_val, C0_val, map_add]
  have hC0_pow : ∀ (a : K1) (k : ℕ), (C0 (a ^ k) : K2) = (C0 a : K2) ^ k := fun a k => by
    rw [C0_val, C0_val, map_pow]
  have ht_sub : ∀ a b : ℕ, b ≤ a → t ^ a * (t ^ b)⁻¹ = t ^ (a - b) := fun a b hba => by
    have hsp : t ^ a = t ^ (a - b) * t ^ b := by rw [← pow_add]; congr 1; omega
    rw [hsp, mul_assoc, mul_inv_cancel₀ (pow_ne_zero b ht_ne), mul_one]
  let A7 : Matrix (Fin 4) (Fin 4) (Reg0 K1) := Matrix.of fun r c =>
    let ab := n7RowExp r; let cd := n7ColExp c
    (∑ p : R6, ∑ q : R6, C0 (tourEntry (K := K1) (L.adj p.1 q.1) * (w6 p + w6 q) ^ 2 *
      w6 p ^ (ab.1.1 + cd.2.1) * w6 q ^ (ab.2.1 + cd.1.1)) * lagReg6 p * lagReg6 q) +
    (eps0 ^ (3 - (ab.2.1 + cd.1.1)) * ∑ p : R6, C0 (tourEntry (K := K1) (L.adj p.1 v₆) * w6 p ^ (ab.1.1 + cd.2.1)) * lagReg6 p * lagRegV6 * f_t p ^ 2) +
    (eps0 ^ (3 - (ab.1.1 + cd.2.1)) * ∑ q : R6, C0 (tourEntry (K := K1) (L.adj v₆ q.1) * w6 q ^ (ab.2.1 + cd.1.1)) * lagRegV6 * lagReg6 q * f_t q ^ 2)
  have hscaled7 : ((t ^ 2)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) K2)) * M4_n7 L w7 * 1 = A7.map (Reg0 K1).subtype := by
    rw [Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    ext r c
    have hbd : (n7RowExp r).1.1 + (n7ColExp c).2.1 ≤ 2 ∧ (n7RowExp r).2.1 + (n7ColExp c).1.1 ≤ 3 := by
      fin_cases r <;> fin_cases c <;> simp [n7RowExp, n7ColExp]
    simp only [Matrix.smul_apply, smul_eq_mul, M4_n7, A7, Matrix.map_apply, Matrix.of_apply,
      Subring.coe_subtype, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
      ht_eps, hC0_mul, hC0_add, hC0_pow, hteC]
    have hdbl : (∑ p : Fin 7, ∑ q : Fin 7, tourEntry (K := K2) (L.adj p q) * lagWt w7 p * lagWt w7 q * (w7 p + w7 q) ^ 2 *
          w7 p ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w7 q ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) =
        (∑ p : R6, ∑ q : R6, tourEntry (K := K2) (L.adj p.1 q.1) * lagWt w7 p.1 * lagWt w7 q.1 * (w7 p.1 + w7 q.1) ^ 2 *
          w7 p.1 ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w7 q.1 ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) +
        (∑ p : R6, tourEntry (K := K2) (L.adj p.1 v₆) * lagWt w7 p.1 * lagWt w7 v₆ * (w7 p.1 + w7 v₆) ^ 2 *
          w7 p.1 ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w7 v₆ ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) +
        (∑ q : R6, tourEntry (K := K2) (L.adj v₆ q.1) * lagWt w7 v₆ * lagWt w7 q.1 * (w7 v₆ + w7 q.1) ^ 2 *
          w7 v₆ ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * w7 q.1 ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1)) := by
      rw [sum_split_a v₆]; simp_rw [sum_split_a v₆, Finset.sum_add_distrib]
      simp only [L.irrefl, tourEntry_zero, zero_mul, zero_add]; ring
    rw [hdbl, mul_add, mul_add]
    congr 1
    · congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [hlag7_R6 p, hlag7_R6 q, hw7_R6 p, hw7_R6 q]
        have ht0 : (t ^ 2)⁻¹ * (t * t) = 1 := by rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 ht_ne)]
        calc _ = (tourEntry (K := K2) (L.adj p.1 q.1) * ((C0 (w6 p) : K2) + C0 (w6 q)) ^ 2 *
              (C0 (w6 p)) ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) * (C0 (w6 q)) ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1) *
              lagReg6 p * lagReg6 q) * ((t ^ 2)⁻¹ * (t * t)) := by ring
          _ = _ := by rw [ht0, mul_one]
      · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [hlag7_R6 p, hlag7_v6, hp_v6 p, hw7_R6 p, hw7_v6, mul_pow, inv_pow, inv_pow]
        have ht_eq : (t ^ 2)⁻¹ * t * t ^ 6 * (t ^ 2)⁻¹ * (t ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1))⁻¹ =
            t ^ (3 - ((n7RowExp r).2.1 + (n7ColExp c).1.1)) := by
          have hinv : (t ^ 2)⁻¹ * (t ^ 2)⁻¹ * (t ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1))⁻¹ =
              (t ^ (4 + ((n7RowExp r).2.1 + (n7ColExp c).1.1)))⁻¹ := by
            rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
          calc _ = (t * t ^ 6) * ((t ^ 2)⁻¹ * (t ^ 2)⁻¹ * (t ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1))⁻¹) := by ring
            _ = t ^ 7 * (t ^ (4 + ((n7RowExp r).2.1 + (n7ColExp c).1.1)))⁻¹ := by rw [← pow_succ', hinv]
            _ = t ^ (7 - (4 + ((n7RowExp r).2.1 + (n7ColExp c).1.1))) := ht_sub _ _ (by omega)
            _ = _ := by congr 1; omega
        calc _ = (tourEntry (K := K2) (L.adj p.1 v₆) * (C0 (w6 p) : K2) ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1) *
              lagReg6 p * lagRegV6 * (f_t p : K2) ^ 2) *
              ((t ^ 2)⁻¹ * t * t ^ 6 * (t ^ 2)⁻¹ * (t ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1))⁻¹) := by ring
          _ = _ := by rw [ht_eq]; ring
    · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [hlag7_v6, hlag7_R6 q, add_comm (w7 v₆) (w7 q.1), hp_v6 q, hw7_v6, hw7_R6 q, mul_pow, inv_pow, inv_pow]
      have ht_eq : (t ^ 2)⁻¹ * t ^ 6 * t * (t ^ 2)⁻¹ * (t ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹ =
          t ^ (3 - ((n7RowExp r).1.1 + (n7ColExp c).2.1)) := by
        have hinv : (t ^ 2)⁻¹ * (t ^ 2)⁻¹ * (t ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹ =
            (t ^ (4 + ((n7RowExp r).1.1 + (n7ColExp c).2.1)))⁻¹ := by
          rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
        calc _ = (t ^ 6 * t) * ((t ^ 2)⁻¹ * (t ^ 2)⁻¹ * (t ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹) := by ring
          _ = t ^ 7 * (t ^ (4 + ((n7RowExp r).1.1 + (n7ColExp c).2.1)))⁻¹ := by rw [← pow_succ, hinv]
          _ = t ^ (7 - (4 + ((n7RowExp r).1.1 + (n7ColExp c).2.1))) := ht_sub _ _ (by omega)
          _ = _ := by congr 1; omega
      calc _ = (tourEntry (K := K2) (L.adj v₆ q.1) * (C0 (w6 q) : K2) ^ ((n7RowExp r).2.1 + (n7ColExp c).1.1) *
            lagRegV6 * lagReg6 q * (f_t q : K2) ^ 2) *
            ((t ^ 2)⁻¹ * t ^ 6 * t * (t ^ 2)⁻¹ * (t ^ ((n7RowExp r).1.1 + (n7ColExp c).2.1))⁻¹) := by ring
        _ = _ := by rw [ht_eq]; ring
  refine det_ne_zero_of_scaled_reg0 (M4_n7 L w7) _ 1 A7 hscaled7 ?_
  have hev7 : A7.map eval0 = M4_6_mat L v₆ w6 := by
    ext r c
    have hbd1 : 3 - ((n7RowExp r).1.1 + (n7ColExp c).2.1) ≠ 0 := by fin_cases r <;> fin_cases c <;> simp [n7RowExp, n7ColExp]
    have hbd2 : (n7RowExp r).2.1 + (n7ColExp c).1.1 ≤ 3 := by fin_cases r <;> fin_cases c <;> simp [n7RowExp, n7ColExp]
    simp only [A7, M4_6_mat, Matrix.map_apply, Matrix.of_apply, map_add, map_mul, map_pow, map_sum,
      eval0_eps0, zero_pow hbd1, zero_mul, add_zero, eval0_C0, hlagReg6_ev, hlagRegV6_ev, hft_ev, one_pow, mul_one]
    congr 1
    · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    · by_cases h3 : (n7RowExp r).2.1 + (n7ColExp c).1.1 = 3
      · simp only [h3, Nat.sub_self, pow_zero, one_mul, ↓reduceIte]
        exact Finset.sum_congr rfl fun p _ => by ring
      · have hpos : 3 - ((n7RowExp r).2.1 + (n7ColExp c).1.1) ≠ 0 := by omega
        simp [h3, zero_pow hpos]
  rw [hev7]; exact hM4_6_ne

/-- **Base Case `N = 7, (2, 2)` (`conjd_n7_22`, 100% Pure Math):**
For EVERY tournament `L` on `Fin 7`, the bilinear form `B_{7, L}` on `P_{2, 2}` is
non-degenerate over BOTH `𝔽₂(w₁, ..., w₇)` AND `ℚ(w₁, ..., w₇)`! -/
theorem conjd_n7_22 (L : Tournament (Fin 7)) :
    (biformMat L (genNodes 7 (ZMod 2)) 2 2).det ≠ 0 ∧
    (biformMat L (genNodes 7 ℚ) 2 2).det ≠ 0 := by
  refine biform_n7_22_of_M4_det_ne_zero L (M4_n7_genField_of_char2_witness L ?_)
  rcases exists_pair_23_n7 L with ⟨v₅, v₆, hv56, h23⟩
  let R6 := {x : Fin 7 // x ≠ v₆}
  have hcard6 : Fintype.card R6 = 6 := by
    have : Fintype.card R6 = (Finset.univ.erase v₆).card := by rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let v₅' : R6 := ⟨v₅, hv56⟩
  let R5 := {x : R6 // x ≠ v₅'}
  have hcard5 : Fintype.card R5 = 5 := by
    have : Fintype.card R5 = (Finset.univ.erase v₅').card := by rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard6]
  let L₅ : Tournament R5 := inducedTournament (inducedTournament L (fun x => x ≠ v₆)) (fun x => x ≠ v₅')
  rcases det_T2_ne_zero_n5 hcard5 L₅ with ⟨K0, _, _, w5, hw5, hT2_ne⟩
  let f5 : R5 → ZMod 2 := fun x => L.adj x.1.1 v₅ + L.adj x.1.1 v₆
  have hf5_card : (Finset.univ.filter fun x : R5 => f5 x = 1).card = 2 ∨
      (Finset.univ.filter fun x : R5 => f5 x = 1).card = 3 := by
    have hbij : (Finset.univ.filter fun x : R5 => f5 x = 1).card =
        (Finset.univ.filter fun x : Fin 7 => x ≠ v₅ ∧ x ≠ v₆ ∧ L.adj x v₅ ≠ L.adj x v₆).card := by
      refine Finset.card_bij (fun x _ => x.1.1)
        (fun x hx => by
          have h1 : L.adj x.1.1 v₅ + L.adj x.1.1 v₆ = 1 := (Finset.mem_filter.mp hx).2
          have hne : L.adj x.1.1 v₅ ≠ L.adj x.1.1 v₆ := by
            have hz : ∀ a b : ZMod 2, a + b = 1 → a ≠ b := by decide
            exact hz _ _ h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => x.2 (Subtype.ext h), x.1.2, hne⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
        (fun x hx => by
          rcases (Finset.mem_filter.mp hx).2 with ⟨hx5, hx6, hne⟩
          have h1 : L.adj x v₅ + L.adj x v₆ = 1 := by
            have hz : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
            exact hz _ _ hne
          exact ⟨⟨⟨x, hx6⟩, fun h => hx5 (congrArg Subtype.val h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
    rw [hbij]; exact h23
  have hH2_ne : (Matrix.of fun i j : Fin 2 =>
      ∑ x : R5, tourEntry (K := K0) (L.adj x.1.1 v₅'.1 + L.adj x.1.1 v₆) * lagWt w5 x * w5 x ^ (i.1 + j.1)).det ≠ 0 :=
    det_H2_ne_zero_n5 hcard5 hw5 f5 hf5_card
  rcases n7_M4_6_step L v₆ v₅' w5 hw5 hT2_ne hH2_ne with ⟨w6, hw6_inj, hM4_6_ne⟩
  rcases n7_M4_7_step L v₆ w6 hw6_inj hM4_6_ne with ⟨w7, hw7_inj, hM4_7_ne⟩
  exact ⟨RatFunc (RatFunc K0), inferInstance, inferInstance, w7, hw7_inj, hM4_7_ne⟩

end CaseN7

end Harborth.Paper2
