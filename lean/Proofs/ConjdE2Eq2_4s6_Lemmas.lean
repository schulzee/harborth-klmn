/-
Harborth Conjecture — Combinatorial & Algebraic Lemmas for Theorem 1.24 (`N = 4s + 6, (4s + 1, 2)`)

Formalizes the four standalone engine lemmas of `PROOF_CONJD_4S6_ALL.md` (`[1-ref]`, Astra 6.2 Audit #78):
1. **Lemma 1.1 (`source_adjacent_g4_cycle_exists`):** For EVERY `s ≥ 0` and EVERY tournament `L` on
   `4s + 6` vertices, there exists a 4-partition `V(L) = B₁' ⊔ B₂' ⊔ B₃ ⊔ B₄` (`|B₁'| = |B₂'| = s + 1`,
   `|B₃| = |B₄| = s + 2`) with `g(B₁', B₂') = 1`, `g(B₃, B₄) = 1`,
   `det [1_{B₃} | L[B₃, B₂']] = 1`, and `det [1_{B₄} | L[B₄, B₁']] = 1`.
2. **Lemma 1.2 (`pigeonhole_extract_vstar`):** For EVERY `s ≥ 1` and partition from Lemma 1.1, there
   exists `v_* ∈ B₄` such that `B₁'` is an `(s + 1)`-base of BOTH `S₁ := B₂'` and `S₂ := B₄ \ {v_*}`,
   and the unique nonzero left-kernel vectors `c₃^{(1)}, c₃^{(2)} ∈ 𝔽₂^{B₃}` are DISTINCT (`c₃^{(1)} ≠ c₃^{(2)}`)
   with `ε₂ = ⟨c₃^{(2)}, T_{v_*}^{(2)}|_{B₃}⟩ = 1`.
3. **Lemma 2.1 (`det_shifted_schur_vandermonde`):** Exact closed-form evaluation of the shifted
   Schur-Vandermonde determinant `det M_BR(U; S, x_*) = Π_U⁻¹ V(U)⁻¹ ∑_{y ∈ U} α_y w_y` in char 2.
4. **Zero-Pfaffian Block-Triangular Identity (`det_cramer_coupled_char2`):** Exact evaluation
   `det M = (ψ₁ᵀ B₁₂ ψ₂)^2` for any char-2 alternating-bordered coupled system whose Cramer top minors
   `D₁, D₂` are nonzero.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import SeidelAndAsymLimit

open scoped BigOperators Matrix

namespace Harborth.Paper2

/-! ### Section 0: Char-2 Sign-Free Reindexing & Determinant Helpers -/

section Char2DetHelpers

/-- In characteristic 2, permuting rows and columns independently does not change the determinant
(since every permutation sign is `±1 = 1` in char 2). -/
lemma det_submatrix_equiv_char2 {n m K : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [CommRing K] [CharP K 2] (e₁ e₂ : n ≃ m) (A : Matrix m m K) :
    (A.submatrix e₁ e₂).det = A.det := by
  have h1 : A.submatrix e₁ e₂ = (A.submatrix e₂ e₂).submatrix (e₁.trans e₂.symm) id := by
    ext i j; simp
  rw [h1, Matrix.det_permute, Matrix.det_submatrix_equiv_self]
  have hsign : ((Equiv.Perm.sign (e₁.trans e₂.symm) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with h | h
    · simp [h]
    · simp [h, char2_neg_eq (1 : K)]
  rw [hsign, one_mul]

/-- In characteristic 2, `det (A.submatrix e₁ e₂) = det A` for `e₁ : m ≃ n`, `e₂ : m ≃ n`. -/
lemma det_reindex_char2 {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing K] [CharP K 2] (e₁ e₂ : m ≃ n) (A : Matrix m m K) :
    (A.reindex e₁ e₂).det = A.det := by
  simpa [Matrix.reindex_apply] using det_submatrix_equiv_char2 e₁.symm e₂.symm A

/-- Expanding a `1`-column-bordered matrix whose last column equals `Pi.single (Fin.last n) 1`. -/
lemma det_last_col_single_char2 {n : ℕ} {K : Type*} [CommRing K] [CharP K 2]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hcol : ∀ i : Fin (n + 1), M i (Fin.last n) = if i = Fin.last n then 1 else 0) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column M (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · have hsign : (-1 : K) ^ ((Fin.last n : Fin (n + 1)).1 + (Fin.last n : Fin (n + 1)).1) = 1 := by
      simp [char2_neg_eq (1 : K)]
    rw [hsign, one_mul, hcol (Fin.last n), if_pos rfl, one_mul]
    congr 1; ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_last]
  · intro i _ hi
    rw [hcol i, if_neg hi, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Expanding a `0`-column-bordered matrix whose first column equals `Pi.single 0 1`. -/
lemma det_first_col_single_char2 {n : ℕ} {K : Type*} [CommRing K] [CharP K 2]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hcol : ∀ i : Fin (n + 1), M i 0 = if i = 0 then 1 else 0) :
    M.det = (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero M]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [hcol 0]
  · intro i _ hi
    rw [hcol i, if_neg hi, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- In char 2, if `M` has col `0` equal to `Pi.single (Fin.last n) 1`, its det equals the det of
the top-right `n × n` submatrix (`rows 0..n-1, cols 1..n`). -/
lemma det_first_col_last_one_char2 {n : ℕ} {K : Type*} [CommRing K] [CharP K 2]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hcol : ∀ i : Fin (n + 1), M i 0 = if i = Fin.last n then 1 else 0) :
    M.det = (M.submatrix Fin.castSucc Fin.succ).det := by
  rw [Matrix.det_succ_column_zero M]
  rw [Finset.sum_eq_single (Fin.last n)]
  · have hsign : (-1 : K) ^ (Fin.last n : Fin (n + 1)).1 = 1 := by simp [char2_neg_eq (1 : K)]
    rw [hsign, one_mul, hcol (Fin.last n), if_pos rfl, one_mul]
    congr 1; ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_last]
  · intro i _ hi
    rw [hcol i, if_neg hi, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- In char 2, `blockDet` is symmetric: `g(A, B) = g(B, A)` for equal-size `A, B`. -/
lemma g_symm_finset' {V : Type} [Fintype V] [DecidableEq V] (L : Tournament V)
    (A B : Finset V) (hcard : A.card = B.card) :
    blockDet (Matrix.of L.adj) A B + blockDet (Matrix.of (fun u v => L.adj v u)) A B =
    blockDet (Matrix.of L.adj) B A + blockDet (Matrix.of (fun u v => L.adj v u)) B A := by
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
  let eB : Fin A.card ≃ B := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  rw [blockDet_eq_det _ A B eA eB, blockDet_eq_det _ A B eA eB,
      blockDet_eq_det _ B A eB eA, blockDet_eq_det _ B A eB eA]
  have h1 : ((Matrix.of L.adj).submatrix (fun i => (eA i).1) (fun j => (eB j).1)).det =
      ((Matrix.of (fun u v => L.adj v u)).submatrix (fun i => (eB i).1) (fun j => (eA j).1)).det := by
    rw [← Matrix.det_transpose]; congr 1
  have h2 : ((Matrix.of (fun u v => L.adj v u)).submatrix (fun i => (eA i).1) (fun j => (eB j).1)).det =
      ((Matrix.of L.adj).submatrix (fun i => (eB i).1) (fun j => (eA j).1)).det := by
    rw [← Matrix.det_transpose]; congr 1
  rw [h1, h2, add_comm]

/-- Adding column `0` (`1`) to columns `1..n` does not change `det` in `ZMod 2`. -/
lemma det_add_col0_to_rest_zmod2 {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (h0 : ∀ i, M i 0 = 1) :
    (Matrix.of fun i j : Fin (n + 1) => if j = 0 then 1 else M i j + 1).det = M.det := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
    Matrix.of fun i j => if i = j then 1 else if i = 0 then 1 else 0
  have hU_det : U.det = 1 := by
    have htri : U.BlockTriangular id := fun i j hij => by
      have hne : i ≠ j := ne_of_gt hij
      have hi0 : i ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hij
      simp [U, hne, hi0]
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ => by simp [U]
  have hmul : Matrix.of (fun i j : Fin (n + 1) => if j = 0 then 1 else M i j + 1) = M * U := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, U]
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl, Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [h0 i]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hj, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      have hrest : (∑ k ∈ ((Finset.univ : Finset (Fin (n + 1))).erase 0).erase j,
          M i k * (if k = j then 1 else if k = 0 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hkj, hk0]
      rw [hrest, add_zero, if_neg (Ne.symm hj), if_pos rfl, if_pos rfl, h0 i, one_mul, mul_one, add_comm]
  rw [hmul, Matrix.det_mul, hU_det, mul_one]

/-- A `ZMod 2` matrix `augF2Mat` with `det = 1` implies `AffColIndep`. -/
lemma affColIndep_of_augF2Mat_det_eq_one {U : Type*} [Fintype U] [DecidableEq U] {m : ℕ}
    (eU : Fin (m + 1) ≃ U) (v : Fin m → U → ZMod 2)
    (hdet : (augF2Mat eU v).det = 1) : AffColIndep v := by
  intro c α hrel
  let x : Fin (m + 1) → ZMod 2 := Fin.cases α c
  have hmul : (augF2Mat eU v) *ᵥ x = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, augF2Mat, Matrix.of_apply,
      x, Fin.cases_zero, Fin.cases_succ, one_mul, Pi.zero_apply]
    have hri := hrel (eU i)
    have hsum : (∑ j : Fin m, v j (eU i) * c j) = ∑ j : Fin m, c j * v j (eU i) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum, add_comm]; exact hri
  have hunit : IsUnit (augF2Mat eU v).det := by rw [hdet]; exact isUnit_one
  have hx0 : x = 0 := by
    have h := congrArg ((augF2Mat eU v)⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact ⟨fun j => by simpa [x] using congrFun hx0 j.succ, by simpa [x] using congrFun hx0 0⟩

end Char2DetHelpers

/-! ### Section 1: Lemma 1.1 — Source-Adjacent `g`-4-Cycle Parity Theorem (ALL `s ≥ 0`) -/

section Lemma11

/-- Canonicalize any balanced `ZMod 4` coloring `col ∈ ord4Part k` (`k ≥ 1`) into `can4Part hk`
via the unique `D₄` symmetry `c ↦ a * (c - col 0)` (`a ∈ {1, 3}`). -/
private def canonD4 {k : ℕ} (hk : 1 ≤ k) (col : Fin (4 * k) → ZMod 4) : Fin (4 * k) → ZMod 4 :=
  let col1 : Fin (4 * k) → ZMod 4 := fun v => col v - col ⟨0, by omega⟩
  if h : (colorClass col1 1).Nonempty ∧ (colorClass col1 3).Nonempty then
    if (colorClass col1 1).min' h.1 < (colorClass col1 3).min' h.2 then col1
    else fun v => -(col1 v)
  else col1

private lemma colorClass_comp_affine {k : ℕ} (col : Fin (4 * k) → ZMod 4) (a b : ZMod 4)
    (ha : a = 1 ∨ a = 3) (c : ZMod 4) :
    colorClass (fun v => a * (col v - b)) c = colorClass col (a * c + b) := by
  ext v
  simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases ha with rfl | rfl
  · constructor <;> intro h <;> linear_combination h
  · constructor
    · intro h
      have h3 : (3 : ZMod 4) * 3 = 1 := by decide
      calc col v = 1 * (col v - b) + b := by ring
        _ = (3 * 3) * (col v - b) + b := by rw [h3]
        _ = 3 * (3 * (col v - b)) + b := by ring
        _ = 3 * c + b := by rw [h]
    · intro h; rw [h]
      have h3 : (3 : ZMod 4) * 3 = 1 := by decide
      calc (3 : ZMod 4) * (3 * c + b - b) = (3 * 3) * c := by ring
        _ = c := by rw [h3, one_mul]

private lemma ord4Part_comp_affine {k : ℕ} {col : Fin (4 * k) → ZMod 4}
    (hcol : col ∈ ord4Part k) (a b : ZMod 4) (ha : a = 1 ∨ a = 3) :
    (fun v => a * (col v - b)) ∈ ord4Part k := by
  rw [mem_ord4Part] at hcol ⊢
  intro c; rw [colorClass_comp_affine col a b ha c]; exact hcol _

private lemma g4Weight_comp_affine {k : ℕ} (T : Tournament (Fin (4 * k)))
    {col : Fin (4 * k) → ZMod 4} (hcol : col ∈ ord4Part k) (a b : ZMod 4) (ha : a = 1 ∨ a = 3) :
    g4Weight T (fun v => a * (col v - b)) = g4Weight T col := by
  unfold g4Weight
  have hcard : ∀ c : ZMod 4, (colorClass col c).card = k := mem_ord4Part.mp hcol
  rcases ha with rfl | rfl
  · let e : ZMod 4 ≃ ZMod 4 := Equiv.subRight b
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hcc : ∀ d, colorClass (fun v => col v - b) d = colorClass col (d + b) := fun d => by
      simpa using colorClass_comp_affine col 1 b (Or.inl rfl) d
    have he : e c = c - b := rfl
    simp only [one_mul, he, hcc, sub_add_cancel]
    have hc1 : c - b + 1 + b = c + 1 := by ring
    rw [hc1]
  · let e : ZMod 4 ≃ ZMod 4 :=
      { toFun := fun c => 3 * (c + 1 - b)
        invFun := fun d => 3 * d + b - 1
        left_inv := fun c => by
          have : ∀ x y : ZMod 4, 3 * (3 * (x + 1 - y)) + y - 1 = x := by decide
          exact this c b
        right_inv := fun d => by
          have : ∀ x y : ZMod 4, 3 * (3 * x + y - 1 + 1 - y) = x := by decide
          exact this d b }
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [e, Equiv.coe_fn_mk, colorClass_comp_affine col 3 b (Or.inr rfl)]
    have h1 : 3 * (3 * (c + 1 - b)) + b = c + 1 := by
      have : ∀ x y : ZMod 4, 3 * (3 * (x + 1 - y)) + y = x + 1 := by decide
      exact this c b
    have h2 : 3 * (3 * (c + 1 - b) + 1) + b = c := by
      have : ∀ x y : ZMod 4, 3 * (3 * (x + 1 - y) + 1) + y = x := by decide
      exact this c b
    rw [h1, h2]
    exact g_symm_finset' T _ _ (by rw [hcard, hcard])

private lemma canonD4_eq_affine {k : ℕ} (hk : 1 ≤ k) (col : Fin (4 * k) → ZMod 4) :
    ∃ a : ZMod 4, (a = 1 ∨ a = 3) ∧ canonD4 hk col = fun v => a * (col v - col ⟨0, by omega⟩) := by
  unfold canonD4
  dsimp only
  split_ifs with h1 h2
  · exact ⟨1, Or.inl rfl, funext fun v => by ring⟩
  · refine ⟨3, Or.inr rfl, funext fun v => ?_⟩
    have h3 : (3 : ZMod 4) = -1 := by decide
    rw [h3]; ring
  · exact ⟨1, Or.inl rfl, funext fun v => by ring⟩

private lemma canonD4_mem_can4Part {k : ℕ} (hk : 1 ≤ k) {col : Fin (4 * k) → ZMod 4}
    (hcol : col ∈ ord4Part k) : canonD4 hk col ∈ can4Part hk := by
  let col1 : Fin (4 * k) → ZMod 4 := fun v => col v - col ⟨0, by omega⟩
  have hcol1 : col1 ∈ ord4Part k := by
    have := ord4Part_comp_affine hcol 1 (col ⟨0, by omega⟩) (Or.inl rfl)
    simpa [col1] using this
  have h1 : (colorClass col1 1).Nonempty := colorClass_nonempty hk hcol1 1
  have h3 : (colorClass col1 3).Nonempty := colorClass_nonempty hk hcol1 3
  have hne : (colorClass col1 1).min' h1 ≠ (colorClass col1 3).min' h3 := by
    intro h
    have m1 := (Finset.mem_filter.mp (Finset.min'_mem _ h1)).2
    have m3 := (Finset.mem_filter.mp (Finset.min'_mem _ h3)).2
    rw [h, m3] at m1
    revert m1; decide
  unfold canonD4
  simp only [show (fun v => col v - col ⟨0, by omega⟩) = col1 from rfl, h1, h3, and_self, ↓reduceDIte]
  split_ifs with hlt
  · simp only [can4Part, Finset.mem_filter]
    exact ⟨hcol1, by simp [col1], h1, h3, hlt⟩
  · have hgt : (colorClass col1 3).min' h3 < (colorClass col1 1).min' h1 :=
      lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hneg_eq : (fun v => -(col1 v)) = fun v => 3 * (col v - col ⟨0, by omega⟩) := funext fun v => by
      have h3' : (3 : ZMod 4) = -1 := by decide
      rw [h3']; ring
    have hneg_ord : (fun v => -(col1 v)) ∈ ord4Part k := by
      rw [hneg_eq]; exact ord4Part_comp_affine hcol 3 (col ⟨0, by omega⟩) (Or.inr rfl)
    have hcc1 : colorClass (fun v => -(col1 v)) 1 = colorClass col1 3 := by
      ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize col1 v = z; revert z; decide
    have hcc3 : colorClass (fun v => -(col1 v)) 3 = colorClass col1 1 := by
      ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize col1 v = z; revert z; decide
    simp only [can4Part, Finset.mem_filter]
    refine ⟨hneg_ord, by simp, hcc1 ▸ h3, hcc3 ▸ h1, ?_⟩
    rw [min'_congr hcc1 (hcc1 ▸ h3), min'_congr hcc3 (hcc3 ▸ h1)]
    exact hgt

private lemma canonD4_unique {k : ℕ} (hk : 1 ≤ k) {col₁ col₂ : Fin (4 * k) → ZMod 4}
    (h1 : col₁ ∈ can4Part hk) (h2 : col₂ ∈ can4Part hk)
    (a b : ZMod 4) (ha : a = 1 ∨ a = 3)
    (heq : ∀ v, col₂ v = a * (col₁ v - b)) : col₂ = col₁ := by
  have h1p := (Finset.mem_filter.mp h1).2
  have h2p := (Finset.mem_filter.mp h2).2
  have h0 := heq ⟨0, by omega⟩
  rw [h1p.1, h2p.1, zero_sub] at h0
  have hb0 : b = 0 := by
    rcases ha with rfl | rfl
    · have : ∀ x : ZMod 4, 0 = 1 * -x → x = 0 := by decide
      exact this b h0
    · have : ∀ x : ZMod 4, 0 = 3 * -x → x = 0 := by decide
      exact this b h0
  subst hb0
  rcases ha with rfl | rfl
  · funext v; simpa using heq v
  · exfalso
    have hcc1 : colorClass col₂ 1 = colorClass col₁ 3 := by
      ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, heq v, sub_zero]
      generalize col₁ v = z; revert z; decide
    have hcc3 : colorClass col₂ 3 = colorClass col₁ 1 := by
      ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, heq v, sub_zero]
      generalize col₁ v = z; revert z; decide
    rcases h1p.2 with ⟨ne1, ne3, hlt1⟩
    rcases h2p.2 with ⟨ne1', ne3', hlt2⟩
    rw [min'_congr hcc1 ne1', min'_congr hcc3 ne3'] at hlt2
    exact lt_asymm hlt1 hlt2

set_option maxHeartbeats 1200000 in
/-- **Lemma 1.1 (The `(4s + 6)` Source-Adjacent `g`-4-Cycle Theorem — ALL `s ≥ 0`):**
For EVERY integer `s ≥ 0` and EVERY tournament `L` on `N = 4s + 6` vertices, there exists a
4-partition `V(L) = B₁' ⊔ B₂' ⊔ B₃ ⊔ B₄` (`|B₁'| = |B₂'| = s + 1`, `|B₃| = |B₄| = s + 2`) with:
1. `g(B₁', B₂') = 1`,
2. `g(B₃, B₄) = 1`,
3. `AffColIndep` of `L[·, B₂']` on `B₃` (`det [1_{B₃} | L[B₃, B₂']] = 1`),
4. `AffColIndep` of `L[·, B₁']` on `B₄` (`det [1_{B₄} | L[B₄, B₁']] = 1`). -/
theorem source_adjacent_g4_cycle_exists (s : ℕ) (L : Tournament (Fin (4 * s + 6))) :
    ∃ (B₁' B₂' B₃ B₄ : Finset (Fin (4 * s + 6))),
      Disjoint B₁' B₂' ∧ Disjoint B₁' B₃ ∧ Disjoint B₁' B₄ ∧
      Disjoint B₂' B₃ ∧ Disjoint B₂' B₄ ∧ Disjoint B₃ B₄ ∧
      B₁' ∪ B₂' ∪ B₃ ∪ B₄ = Finset.univ ∧
      B₁'.card = s + 1 ∧ B₂'.card = s + 1 ∧ B₃.card = s + 2 ∧ B₄.card = s + 2 ∧
      (blockDet (Matrix.of L.adj) B₁' B₂' + blockDet (Matrix.of (fun u v => L.adj v u)) B₁' B₂' = 1) ∧
      (blockDet (Matrix.of L.adj) B₃ B₄ + blockDet (Matrix.of (fun u v => L.adj v u)) B₃ B₄ = 1) ∧
      (∀ (e₂ : Fin (s + 1) ≃ B₂'), AffColIndep (fun j (x : B₃) => L.adj x.1 (e₂ j).1)) ∧
      (∀ (e₁ : Fin (s + 1) ≃ B₁'), AffColIndep (fun j (x : B₄) => L.adj x.1 (e₁ j).1)) := by
  let k := s + 2
  have hk : 1 ≤ k := by omega
  have h4k : 4 * k = 4 * s + 6 + 2 := by omega
  let u₀ : Fin (4 * k) := ⟨4 * s + 6, by omega⟩
  let u₁ : Fin (4 * k) := ⟨4 * s + 7, by omega⟩
  have hu01 : u₀ ≠ u₁ := by intro h; have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
  -- Adjoin two dummy sources `u₀ → u₁` and `u₀, u₁ → V(L)`:
  let Lhat : Tournament (Fin (4 * k)) :=
    { adj := fun x y =>
        if x = u₀ then (if y = u₀ then 0 else 1)
        else if y = u₀ then 0
        else if x = u₁ then (if y = u₁ then 0 else 1)
        else if y = u₁ then 0
        else if hx : x.1 < 4 * s + 6 then
          if hy : y.1 < 4 * s + 6 then L.adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ else 0
        else 0
      irrefl := fun x => by
        by_cases hx0 : x = u₀
        · simp [hx0]
        · by_cases hx1 : x = u₁
          · simp [hx1]
          · have hlt : x.1 < 4 * s + 6 := by
              have hne0 : x.1 ≠ 4 * s + 6 := fun h => hx0 (Fin.ext h)
              have hne1 : x.1 ≠ 4 * s + 7 := fun h => hx1 (Fin.ext h)
              omega
            simp [hx0, hx1, hlt, L.irrefl]
      complete := fun x y hxy => by
        by_cases hx0 : x = u₀
        · subst hx0; simp [hxy.symm]
        · by_cases hy0 : y = u₀
          · subst hy0; simp [hx0]
          · by_cases hx1 : x = u₁
            · subst hx1; simp [hx0, hy0, hxy.symm]
            · by_cases hy1 : y = u₁
              · subst hy1; simp [hx0, hy0, hx1]
              · have hxlt : x.1 < 4 * s + 6 := by
                  have : x.1 ≠ 4 * s + 6 := fun h => hx0 (Fin.ext h)
                  have : x.1 ≠ 4 * s + 7 := fun h => hx1 (Fin.ext h); omega
                have hylt : y.1 < 4 * s + 6 := by
                  have : y.1 ≠ 4 * s + 6 := fun h => hy0 (Fin.ext h)
                  have : y.1 ≠ 4 * s + 7 := fun h => hy1 (Fin.ext h); omega
                simp only [hx0, hy0, hx1, hy1, ↓reduceIte, hxlt, hylt, ↓reduceDIte]
                exact L.complete ⟨x.1, hxlt⟩ ⟨y.1, hylt⟩ (fun h => hxy (Fin.ext (by simpa using congrArg Fin.val h))) }
  have hLhat_u0_out : ∀ y : Fin (4 * k), y ≠ u₀ → Lhat.adj u₀ y = 1 := fun y hy => by simp [Lhat, hy]
  have hLhat_u0_in : ∀ x : Fin (4 * k), Lhat.adj x u₀ = 0 := fun x => by by_cases hx : x = u₀ <;> simp [Lhat, hx]
  have hLhat_u1_out : ∀ y : Fin (4 * k), y ≠ u₀ → y ≠ u₁ → Lhat.adj u₁ y = 1 := fun y h0 h1 => by
    simp [Lhat, hu01.symm, h0, h1]
  have hLhat_u1_in : ∀ x : Fin (4 * k), x ≠ u₀ → Lhat.adj x u₁ = 0 := fun x h0 => by
    by_cases h1 : x = u₁ <;> simp [Lhat, h0, h1]
  have hLhat_orig : ∀ (x y : Fin (4 * s + 6)),
      Lhat.adj ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ = L.adj x y := fun x y => by
    have hx0 : (⟨x.1, by omega⟩ : Fin (4 * k)) ≠ u₀ := fun h => by have := congrArg Fin.val h; dsimp [u₀] at this; omega
    have hy0 : (⟨y.1, by omega⟩ : Fin (4 * k)) ≠ u₀ := fun h => by have := congrArg Fin.val h; dsimp [u₀] at this; omega
    have hx1 : (⟨x.1, by omega⟩ : Fin (4 * k)) ≠ u₁ := fun h => by have := congrArg Fin.val h; dsimp [u₁] at this; omega
    have hy1 : (⟨y.1, by omega⟩ : Fin (4 * k)) ≠ u₁ := fun h => by have := congrArg Fin.val h; dsimp [u₁] at this; omega
    simp [Lhat, hx0, hy0, hx1, hy1, x.2, y.2]
  -- Helper: determinant of `Lhat[insert u₀ A, insert u₁ B]` (`u₀ → u₁`, `u₀, u₁` sources):
  have hdet_u01 : ∀ (A B : Finset (Fin (4 * k))),
      u₀ ∉ A → u₁ ∉ A → u₀ ∉ B → u₁ ∉ B → A.card = s + 1 → B.card = s + 1 →
      blockDet (Matrix.of Lhat.adj) (insert u₀ A) (insert u₁ B) +
      blockDet (Matrix.of (fun u v => Lhat.adj v u)) (insert u₀ A) (insert u₁ B) =
      blockDet (Matrix.of Lhat.adj) A B := by
    intro A B hu0A hu1A hu0B hu1B hAc hBc
    let eA : Fin (s + 1) ≃ A := (Fintype.equivFinOfCardEq (by simp [hAc])).symm
    let eB : Fin (s + 1) ≃ B := (Fintype.equivFinOfCardEq (by simp [hBc])).symm
    let eA' : Fin (s + 2) ≃ (insert u₀ A : Finset (Fin (4 * k))) :=
      { toFun := Fin.cases ⟨u₀, Finset.mem_insert_self _ _⟩ (fun i => ⟨(eA i).1, Finset.mem_insert_of_mem (eA i).2⟩)
        invFun := fun x => if hx : x.1 = u₀ then 0 else (eA.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).succ
        left_inv := fun i => Fin.cases (by simp) (fun j => by
          have hne : (eA j).1 ≠ u₀ := fun h => hu0A (h ▸ (eA j).2)
          simp [hne]) i
        right_inv := fun x => by
          by_cases hx : x.1 = u₀
          · simp [hx]; exact Subtype.ext hx.symm
          · simp [hx] }
    let eB' : Fin (s + 2) ≃ (insert u₁ B : Finset (Fin (4 * k))) :=
      { toFun := Fin.cases ⟨u₁, Finset.mem_insert_self _ _⟩ (fun j => ⟨(eB j).1, Finset.mem_insert_of_mem (eB j).2⟩)
        invFun := fun y => if hy : y.1 = u₁ then 0 else (eB.symm ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩).succ
        left_inv := fun j => Fin.cases (by simp) (fun i => by
          have hne : (eB i).1 ≠ u₁ := fun h => hu1B (h ▸ (eB i).2)
          simp [hne]) j
        right_inv := fun y => by
          by_cases hy : y.1 = u₁
          · simp [hy]; exact Subtype.ext hy.symm
          · simp [hy] }
    rw [blockDet_eq_det _ (insert u₀ A) (insert u₁ B) eA' eB',
        blockDet_eq_det _ (insert u₀ A) (insert u₁ B) eA' eB',
        blockDet_eq_det _ A B eA eB]
    have hrev0 : ((Matrix.of (fun u v => Lhat.adj v u)).submatrix (fun i => (eA' i).1) (fun j => (eB' j).1)).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (s + 2)) fun j => ?_
      simp [eA', hLhat_u0_in]
    rw [hrev0, add_zero]
    rw [det_first_col_single_char2]
    · congr 1
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [eA', eB', hLhat_u0_out u₁ hu01.symm]
      · have hne0 : (eA i').1 ≠ u₀ := fun h => hu0A (h ▸ (eA i').2)
        simp [eA', eB', hLhat_u1_in _ hne0]
  -- Helper: `g4_cycle_parity_thm` gives odd count of `g4Cycles hk Lhat`:
  have hodd : ((g4Cycles hk Lhat).card : ZMod 2) = 1 := by
    have ho := (g4_cycle_parity_thm hk Lhat).1
    rw [Nat.odd_iff] at ho
    have : ((g4Cycles hk Lhat).card : ZMod 2) = (((g4Cycles hk Lhat).card % 2 : ℕ) : ZMod 2) := by
      rw [← ZMod.natCast_mod]
    rw [this, ho]; rfl
  let S := g4Cycles hk Lhat
  let S_same := S.filter (fun col => col u₀ = col u₁)
  let S_opp := S.filter (fun col => col u₁ = col u₀ + 2)
  let S_adj := S.filter (fun col => col u₁ = col u₀ + 1 ∨ col u₁ = col u₀ + 3)
  -- Claim A: `S_same = ∅`!
  have hS_same_empty : S_same = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro col hcol
    have hS : col ∈ S := (Finset.mem_filter.mp hcol).1
    have hsame : col u₀ = col u₁ := (Finset.mem_filter.mp hcol).2
    have hcan : col ∈ can4Part hk := (Finset.mem_filter.mp hS).1
    have hord : col ∈ ord4Part k := (Finset.mem_filter.mp hcan).1
    have hgw : g4Weight Lhat col = 1 := (Finset.mem_filter.mp hS).2
    let c := col u₀
    have hc_card : (colorClass col c).card = k := (mem_ord4Part.mp hord) c
    have hc1_card : (colorClass col (c + 1)).card = k := (mem_ord4Part.mp hord) (c + 1)
    let eC : Fin k ≃ colorClass col c := (Fintype.equivFinOfCardEq (by simp [hc_card])).symm
    let eC1 : Fin k ≃ colorClass col (c + 1) := (Fintype.equivFinOfCardEq (by simp [hc1_card])).symm
    have hu0_mem : u₀ ∈ colorClass col c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hu1_mem : u₁ ∈ colorClass col c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame.symm⟩
    have hdisj_c : Disjoint (colorClass col c) (colorClass col (c + 1)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hv1 := (Finset.mem_filter.mp h1).2
      have hv2 := (Finset.mem_filter.mp h2).2
      rw [hv1] at hv2
      have : ∀ z : ZMod 4, z ≠ z + 1 := by decide
      exact this c hv2
    have hi01 : eC.symm ⟨u₀, hu0_mem⟩ ≠ eC.symm ⟨u₁, hu1_mem⟩ := fun h =>
      hu01 (congrArg Subtype.val (eC.symm.injective h))
    have hdet1 : blockDet (Matrix.of Lhat.adj) (colorClass col c) (colorClass col (c + 1)) = 0 := by
      rw [blockDet_eq_det _ _ _ eC eC1]
      refine Matrix.det_zero_of_row_eq hi01 (funext fun j => ?_)
      have hy0 : (eC1 j).1 ≠ u₀ := fun h => Finset.disjoint_left.mp hdisj_c hu0_mem (h ▸ (eC1 j).2)
      have hy1 : (eC1 j).1 ≠ u₁ := fun h => Finset.disjoint_left.mp hdisj_c hu1_mem (h ▸ (eC1 j).2)
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.apply_symm_apply,
        hLhat_u0_out _ hy0, hLhat_u1_out _ hy0 hy1]
    have hdet2 : blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col c) (colorClass col (c + 1)) = 0 := by
      rw [blockDet_eq_det _ _ _ eC eC1]
      refine Matrix.det_eq_zero_of_row_eq_zero (eC.symm ⟨u₀, hu0_mem⟩) fun j => ?_
      simp [hLhat_u0_in]
    have hprod0 : g4Weight Lhat col = 0 := by
      unfold g4Weight
      exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [hdet1, hdet2, add_zero])
    rw [hprod0] at hgw; exact zero_ne_one hgw
  -- Claim B: `(S_opp.card : ZMod 2) = 0` via swapping `u₀ ↔ u₁`!
  have hS_opp_even : (S_opp.card : ZMod 2) = 0 := by
    let sw : Equiv.Perm (Fin (4 * k)) := Equiv.swap u₀ u₁
    let ι_opp : (Fin (4 * k) → ZMod 4) → (Fin (4 * k) → ZMod 4) := fun col => col ∘ sw
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine sum_finset_eq_zero_of_fpf_inv S_opp (fun _ => (1 : ZMod 2)) ι_opp ?_ ?_ ?_ (fun _ _ => rfl)
    · intro col hcol
      have hS := (Finset.mem_filter.mp hcol).1
      have hopp := (Finset.mem_filter.mp hcol).2
      have hcan := (Finset.mem_filter.mp hS).1
      have hord := (Finset.mem_filter.mp hcan).1
      have hgw := (Finset.mem_filter.mp hS).2
      have hcc_sw : ∀ c : ZMod 4, colorClass (ι_opp col) c = (colorClass col c).image sw := by
        intro c; ext v
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ι_opp, Function.comp_apply]
        constructor
        · intro hv; exact ⟨sw v, hv, Equiv.swap_apply_self u₀ u₁ v⟩
        · rintro ⟨x, hx, rfl⟩; rwa [Equiv.swap_apply_self]
      have hord' : ι_opp col ∈ ord4Part k := by
        rw [mem_ord4Part]; intro c
        rw [hcc_sw c, Finset.card_image_of_injective _ sw.injective]
        exact (mem_ord4Part.mp hord) c
      -- Every color class has a vertex `< 4s + 6` (since `k = s + 2 ≥ 2` and `u₀, u₁` are in different classes!),
      -- so `min'` is preserved and `col 0` is preserved!
      have hmin_pres : ∀ c : ZMod 4, ∀ (h1 : (colorClass col c).Nonempty) (h2 : (colorClass (ι_opp col) c).Nonempty),
          (colorClass (ι_opp col) c).min' h2 = (colorClass col c).min' h1 := by
        intro c h1 h2
        have hlt_min : ((colorClass col c).min' h1).1 < 4 * s + 6 := by
          -- At most one of `u₀, u₁` can be in `colorClass col c` (since `col u₁ = col u₀ + 2 ≠ col u₀`), and `k ≥ 2`!
          have hu_ne : col u₀ ≠ col u₁ := by
            rw [hopp]; generalize col u₀ = z; revert z; decide
          have hex : ∃ v ∈ colorClass col c, v ≠ u₀ ∧ v ≠ u₁ := by
            by_contra hall; push Not at hall
            have hsub : colorClass col c ⊆ {u₀, u₁} := fun v hv => by
              by_cases h0 : v = u₀
              · simp [h0]
              · simp [hall v hv h0]
            have hle : (colorClass col c).card ≤ ({u₀, u₁} : Finset _).card := Finset.card_le_card hsub
            -- Actually at most ONE of `u₀, u₁` is in `colorClass col c`:
            have hsub1 : (colorClass col c).card ≤ 1 := by
              by_cases hm0 : u₀ ∈ colorClass col c
              · have hm1 : u₁ ∉ colorClass col c := fun h1' =>
                  hu_ne (((Finset.mem_filter.mp hm0).2).trans ((Finset.mem_filter.mp h1').2).symm)
                have hs1 : colorClass col c ⊆ {u₀} := fun v hv => by
                  rcases Finset.mem_insert.mp (hsub hv) with rfl | h1'
                  · exact Finset.mem_singleton_self _
                  · exfalso; exact hm1 (Finset.mem_singleton.mp h1' ▸ hv)
                exact (Finset.card_le_card hs1).trans (by simp)
              · have hs1 : colorClass col c ⊆ {u₁} := fun v hv => by
                  rcases Finset.mem_insert.mp (hsub hv) with rfl | h1'
                  · exact absurd hv hm0
                  · exact h1'
                exact (Finset.card_le_card hs1).trans (by simp)
            have hck := (mem_ord4Part.mp hord) c
            omega
          rcases hex with ⟨v, hv, hv0, hv1⟩
          have hvlt : v.1 < 4 * s + 6 := by
            have : v.1 ≠ 4 * s + 6 := fun h => hv0 (Fin.ext h)
            have : v.1 ≠ 4 * s + 7 := fun h => hv1 (Fin.ext h); omega
          exact lt_of_le_of_lt (Finset.min'_le _ v hv) hvlt
        let m := (colorClass col c).min' h1
        have hm0 : m ≠ u₀ := fun h => by have := congrArg Fin.val h; dsimp [u₀] at this; omega
        have hm1 : m ≠ u₁ := fun h => by have := congrArg Fin.val h; dsimp [u₁] at this; omega
        have hsw_m : sw m = m := Equiv.swap_apply_of_ne_of_ne hm0 hm1
        have hm_in2 : m ∈ colorClass (ι_opp col) c := by
          rw [hcc_sw c]; exact Finset.mem_image.mpr ⟨m, Finset.min'_mem _ h1, hsw_m⟩
        apply le_antisymm
        · exact Finset.min'_le _ m hm_in2
        · let m2 := (colorClass (ι_opp col) c).min' h2
          have hmem2 : m2 ∈ colorClass (ι_opp col) c := Finset.min'_mem _ h2
          rw [hcc_sw c] at hmem2
          rcases Finset.mem_image.mp hmem2 with ⟨x, hx, hxeq⟩
          change m ≤ m2
          by_cases hx0 : x = u₀
          · subst hx0; rw [← hxeq]
            have : (sw u₀).1 = 4 * s + 7 := by simp [sw, u₁]
            exact Fin.le_def.mpr (by omega)
          · by_cases hx1 : x = u₁
            · subst hx1; rw [← hxeq]
              have : (sw u₁).1 = 4 * s + 6 := by simp [sw, u₀]
              exact Fin.le_def.mpr (by omega)
            · rw [← hxeq, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
              exact Finset.min'_le _ x hx
      have h0_ne0 : (⟨0, by omega⟩ : Fin (4 * k)) ≠ u₀ := fun h => by have := congrArg Fin.val h; dsimp [u₀] at this; omega
      have h0_ne1 : (⟨0, by omega⟩ : Fin (4 * k)) ≠ u₁ := fun h => by have := congrArg Fin.val h; dsimp [u₁] at this; omega
      have hcan' : ι_opp col ∈ can4Part hk := by
        simp only [can4Part, Finset.mem_filter]
        refine ⟨hord', ?_, colorClass_nonempty hk hord' 1, colorClass_nonempty hk hord' 3, ?_⟩
        · change col (sw ⟨0, by omega⟩) = 0
          rw [Equiv.swap_apply_of_ne_of_ne h0_ne0 h0_ne1]
          exact (Finset.mem_filter.mp hcan).2.1
        · rcases (Finset.mem_filter.mp hcan).2.2 with ⟨ne1, ne3, hlt⟩
          rw [hmin_pres 1 ne1 (colorClass_nonempty hk hord' 1), hmin_pres 3 ne3 (colorClass_nonempty hk hord' 3)]
          exact hlt
      have hgw' : g4Weight Lhat (ι_opp col) = 1 := by
        rw [← hgw]; unfold g4Weight
        refine Finset.prod_congr rfl fun c _ => ?_
        have hcard1 : (colorClass col c).card = k := (mem_ord4Part.mp hord) c
        have hcard2 : (colorClass col (c + 1)).card = k := (mem_ord4Part.mp hord) (c + 1)
        let e1 : Fin k ≃ colorClass col c := (Fintype.equivFinOfCardEq (by simp [hcard1])).symm
        let e2 : Fin k ≃ colorClass col (c + 1) := (Fintype.equivFinOfCardEq (by simp [hcard2])).symm
        let e1' : Fin k ≃ colorClass (ι_opp col) c := e1.trans
          { toFun := fun x => ⟨sw x.1, by rw [hcc_sw]; exact Finset.mem_image_of_mem _ x.2⟩
            invFun := fun x => ⟨sw x.1, by
              have hx : x.1 ∈ (colorClass col c).image sw := by simpa only [hcc_sw] using x.2
              rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
              rw [← hyx]; simpa [sw] using hy⟩
            left_inv := fun _ => Subtype.ext (Equiv.swap_apply_self _ _ _)
            right_inv := fun _ => Subtype.ext (Equiv.swap_apply_self _ _ _) }
        let e2' : Fin k ≃ colorClass (ι_opp col) (c + 1) := e2.trans
          { toFun := fun x => ⟨sw x.1, by rw [hcc_sw]; exact Finset.mem_image_of_mem _ x.2⟩
            invFun := fun x => ⟨sw x.1, by
              have hx : x.1 ∈ (colorClass col (c + 1)).image sw := by simpa only [hcc_sw] using x.2
              rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
              rw [← hyx]; simpa [sw] using hy⟩
            left_inv := fun _ => Subtype.ext (Equiv.swap_apply_self _ _ _)
            right_inv := fun _ => Subtype.ext (Equiv.swap_apply_self _ _ _) }
        have hadj_sw : ∀ (i j : Fin k),
            Lhat.adj (sw (e1 i).1) (sw (e2 j).1) = Lhat.adj (e1 i).1 (e2 j).1 ∧
            Lhat.adj (sw (e2 j).1) (sw (e1 i).1) = Lhat.adj (e2 j).1 (e1 i).1 := fun i j => by
          have hx_c : col (e1 i).1 = c := (Finset.mem_filter.mp (e1 i).2).2
          have hy_c : col (e2 j).1 = c + 1 := (Finset.mem_filter.mp (e2 j).2).2
          have hz_ne1 : ∀ z : ZMod 4, z ≠ z + 1 := by decide
          have hz_ne2 : ∀ z : ZMod 4, z + 2 ≠ z + 1 := by decide
          have hz_ne3 : ∀ z : ZMod 4, z + 1 + 2 ≠ z := by decide
          have hnot_both : ¬ (((e1 i).1 = u₀ ∧ (e2 j).1 = u₁) ∨ ((e1 i).1 = u₁ ∧ (e2 j).1 = u₀)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · rw [h1] at hx_c; rw [h2, hopp, hx_c] at hy_c; exact hz_ne2 c hy_c
            · rw [h1, hopp] at hx_c; rw [h2] at hy_c; rw [hy_c] at hx_c; exact hz_ne3 c hx_c
          by_cases hx0 : (e1 i).1 = u₀
          · have hy0 : (e2 j).1 ≠ u₀ := fun h => by rw [hx0] at hx_c; rw [h, hx_c] at hy_c; exact hz_ne1 c hy_c
            have hy1 : (e2 j).1 ≠ u₁ := fun h => hnot_both (Or.inl ⟨hx0, h⟩)
            rw [hx0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy0 hy1]
            simp [hLhat_u0_out _ hy0, hLhat_u1_out _ hy0 hy1, hLhat_u0_in, hLhat_u1_in _ hy0]
          · by_cases hx1 : (e1 i).1 = u₁
            · have hy0 : (e2 j).1 ≠ u₀ := fun h => hnot_both (Or.inr ⟨hx1, h⟩)
              have hy1 : (e2 j).1 ≠ u₁ := fun h => by rw [hx1] at hx_c; rw [h, hx_c] at hy_c; exact hz_ne1 c hy_c
              rw [hx1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy0 hy1]
              simp [hLhat_u0_out _ hy0, hLhat_u1_out _ hy0 hy1, hLhat_u0_in, hLhat_u1_in _ hy0]
            · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
              by_cases hy0 : (e2 j).1 = u₀
              · rw [hy0, Equiv.swap_apply_left]
                simp [hLhat_u0_out _ hx0, hLhat_u1_out _ hx0 hx1, hLhat_u0_in, hLhat_u1_in _ hx0]
              · by_cases hy1 : (e2 j).1 = u₁
                · rw [hy1, Equiv.swap_apply_right]
                  simp [hLhat_u0_out _ hx0, hLhat_u1_out _ hx0 hx1, hLhat_u0_in, hLhat_u1_in _ hx0]
                · rw [Equiv.swap_apply_of_ne_of_ne hy0 hy1]; exact ⟨rfl, rfl⟩
        rw [blockDet_eq_det _ _ _ e1' e2', blockDet_eq_det _ _ _ e1' e2',
            blockDet_eq_det _ _ _ e1 e2, blockDet_eq_det _ _ _ e1 e2]
        congr 1
        · congr 1; ext i j; exact (hadj_sw i j).1
        · congr 1; ext i j; exact (hadj_sw i j).2
      simp only [S_opp, S, g4Cycles, Finset.mem_filter]
      refine ⟨⟨hcan', hgw'⟩, ?_⟩
      simp only [ι_opp, Function.comp_apply, sw, Equiv.swap_apply_left, Equiv.swap_apply_right, hopp]
      have h4 : (2 : ZMod 4) + 2 = 0 := by decide
      rw [add_assoc, h4, add_zero]
    · intro col _; funext v; simp [ι_opp, sw]
    · intro col hcol hEq
      have hopp := (Finset.mem_filter.mp hcol).2
      have h0 := congrFun hEq u₀
      simp only [ι_opp, Function.comp_apply, sw, Equiv.swap_apply_left, hopp] at h0
      generalize col u₀ = z at h0; revert z h0; decide
  -- Hence `(S_adj.card : ZMod 2) = 1`!
  have hS_adj_odd : (S_adj.card : ZMod 2) = 1 := by
    have hpart : S = S_same ∪ S_opp ∪ S_adj := by
      ext col; simp only [S_same, S_opp, S_adj, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hS
        have hcases : col u₁ = col u₀ ∨ col u₁ = col u₀ + 2 ∨ (col u₁ = col u₀ + 1 ∨ col u₁ = col u₀ + 3) := by
          generalize col u₀ = a; generalize col u₁ = b; revert a b; decide
        rcases hcases with h | h | h
        · exact Or.inl (Or.inl ⟨hS, h.symm⟩)
        · exact Or.inl (Or.inr ⟨hS, h⟩)
        · exact Or.inr ⟨hS, h⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint S_same S_opp := by rw [hS_same_empty]; exact Finset.disjoint_empty_left _
    have hd2 : Disjoint (S_same ∪ S_opp) S_adj := by
      rw [hS_same_empty, Finset.empty_union, Finset.disjoint_left]
      intro col h1 h2
      have ho := (Finset.mem_filter.mp h1).2
      have ha := (Finset.mem_filter.mp h2).2
      rw [ho] at ha; generalize col u₀ = z at ha; revert z ha; decide
    have hcard : S.card = S_same.card + S_opp.card + S_adj.card := by
      rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hmod : (S.card : ZMod 2) = (S_same.card : ZMod 2) + (S_opp.card : ZMod 2) + (S_adj.card : ZMod 2) := by
      rw [hcard]; push_cast; rfl
    rw [hodd, hS_same_empty, Finset.card_empty, Nat.cast_zero, hS_opp_even, zero_add, zero_add] at hmod
    exact hmod.symm
  -- Claim C: Partition `S_adj` into `S_good` (`det L[B₂', B₁'] = 0`) and `S_bad` (`det L[B₂', B₁'] = 1`)!
  let S_bad := S_adj.filter (fun col =>
    blockDet (Matrix.of Lhat.adj) ((colorClass col (col u₁)).erase u₁) ((colorClass col (col u₀)).erase u₀) = 1)
  have hS_bad_even : (S_bad.card : ZMod 2) = 0 := by
    let rawSwap (col : Fin (4 * k) → ZMod 4) : Fin (4 * k) → ZMod 4 :=
      fun v => if v = u₀ ∨ v = u₁ then col v else col u₀ + col u₁ - col v
    let ι_bad : (Fin (4 * k) → ZMod 4) → (Fin (4 * k) → ZMod 4) := fun col => canonD4 hk (rawSwap col)
    -- `rawSwap` maps `colorClass` by `c ↦ col u₀ + col u₁ - c` on `V \ {u₀, u₁}`, fixing `u₀, u₁`!
    have hraw_cc : ∀ (col : Fin (4 * k) → ZMod 4), col u₀ ≠ col u₁ →
        (colorClass (rawSwap col) (col u₀) = insert u₀ ((colorClass col (col u₁)).erase u₁)) ∧
        (colorClass (rawSwap col) (col u₁) = insert u₁ ((colorClass col (col u₀)).erase u₀)) ∧
        (∀ c : ZMod 4, c ≠ col u₀ → c ≠ col u₁ →
          colorClass (rawSwap col) c = colorClass col (col u₀ + col u₁ - c)) := by
      intro col hne
      refine ⟨?_, ?_, ?_⟩
      · ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, rawSwap]
        by_cases h0 : v = u₀
        · subst h0; simp
        · by_cases h1 : v = u₁
          · subst h1; simp [hu01.symm, hne.symm]
          · simp only [h0, h1, or_self, ↓reduceIte, false_or, ne_eq, not_false_eq_true, true_and]
            constructor <;> intro h <;> linear_combination -h
      · ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, rawSwap]
        by_cases h0 : v = u₀
        · subst h0; simp [hu01, hne]
        · by_cases h1 : v = u₁
          · subst h1; simp
          · simp only [h0, h1, or_self, ↓reduceIte, false_or, ne_eq, not_false_eq_true, true_and]
            constructor <;> intro h <;> linear_combination -h
      · intro c hc0 hc1; ext v
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, rawSwap]
        by_cases h0 : v = u₀
        · subst h0; simp [hc0.symm]
          intro h; apply hc1; linear_combination h
        · by_cases h1 : v = u₁
          · subst h1; simp [hc1.symm]
            intro h; apply hc0; linear_combination h
          · simp only [h0, h1, or_self, ↓reduceIte]
            constructor <;> intro h <;> linear_combination -h
    have hraw_inv : ∀ (col : Fin (4 * k) → ZMod 4), rawSwap (rawSwap col) = col := fun col => by
      funext v; simp only [rawSwap]
      by_cases h : v = u₀ ∨ v = u₁
      · simp [h]
      · simp [h]
    have hraw_comm : ∀ (col : Fin (4 * k) → ZMod 4) (a b : ZMod 4),
        rawSwap (fun v => a * (col v - b)) = fun v => a * (rawSwap col v - b) := fun col a b => by
      funext v; simp only [rawSwap]
      by_cases h : v = u₀ ∨ v = u₁
      · simp [h]
      · simp only [h, ↓reduceIte]; ring
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine sum_finset_eq_zero_of_fpf_inv S_bad (fun _ => (1 : ZMod 2)) ι_bad ?_ ?_ ?_ (fun _ _ => rfl)
    · -- `ι_bad` maps `S_bad` into `S_bad`!
      intro col hcol
      have hSadj := (Finset.mem_filter.mp hcol).1
      have hbad := (Finset.mem_filter.mp hcol).2
      have hS := (Finset.mem_filter.mp hSadj).1
      have hadj := (Finset.mem_filter.mp hSadj).2
      have hcan := (Finset.mem_filter.mp hS).1
      have hord := (Finset.mem_filter.mp hcan).1
      have hgw := (Finset.mem_filter.mp hS).2
      have hne01 : col u₀ ≠ col u₁ := by
        rcases hadj with h | h <;> rw [h] <;> generalize col u₀ = z <;> revert z <;> decide
      have hcc := hraw_cc col hne01
      have hord_raw : rawSwap col ∈ ord4Part k := by
        rw [mem_ord4Part]; intro c
        by_cases hc0 : c = col u₀
        · rw [hc0, hcc.1]
          have hu0_not : u₀ ∉ (colorClass col (col u₁)).erase u₁ := fun h => by
            have := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2; exact hne01 this
          have hu1_in : u₁ ∈ colorClass col (col u₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          rw [Finset.card_insert_of_notMem hu0_not, Finset.card_erase_of_mem hu1_in, (mem_ord4Part.mp hord) (col u₁)]; omega
        · by_cases hc1 : c = col u₁
          · rw [hc1, hcc.2.1]
            have hu1_not : u₁ ∉ (colorClass col (col u₀)).erase u₀ := fun h => by
              have := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2; exact hne01 this.symm
            have hu0_in : u₀ ∈ colorClass col (col u₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            rw [Finset.card_insert_of_notMem hu1_not, Finset.card_erase_of_mem hu0_in, (mem_ord4Part.mp hord) (col u₀)]; omega
          · rw [hcc.2.2 c hc0 hc1]; exact (mem_ord4Part.mp hord) _
      -- Verify `g4Weight Lhat (rawSwap col) = 1`!
      have hgw_raw : g4Weight Lhat (rawSwap col) = 1 := by
        have hterm_orig : ∀ c : ZMod 4,
            blockDet (Matrix.of Lhat.adj) (colorClass col c) (colorClass col (c + 1)) +
            blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col c) (colorClass col (c + 1)) = 1 := by
          intro c
          by_contra h0
          have hz : blockDet (Matrix.of Lhat.adj) (colorClass col c) (colorClass col (c + 1)) +
              blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col c) (colorClass col (c + 1)) = 0 := by
            generalize (blockDet (Matrix.of Lhat.adj) (colorClass col c) (colorClass col (c + 1)) +
              blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col c) (colorClass col (c + 1))) = z at h0 ⊢
            revert z h0; decide
          have hp0 : g4Weight Lhat col = 0 := Finset.prod_eq_zero (Finset.mem_univ c) hz
          rw [hp0] at hgw; exact zero_ne_one hgw
        have htwin_g : ∀ (A B : Finset (Fin (4 * k))), u₀ ∉ A → u₁ ∉ A → u₀ ∉ B → u₁ ∉ B →
            A.card = s + 1 → B.card = s + 2 →
            blockDet (Matrix.of Lhat.adj) (insert u₀ A) B + blockDet (Matrix.of (fun u v => Lhat.adj v u)) (insert u₀ A) B =
            blockDet (Matrix.of Lhat.adj) (insert u₁ A) B + blockDet (Matrix.of (fun u v => Lhat.adj v u)) (insert u₁ A) B := by
          intro A B h0A h1A h0B h1B hAc hBc
          let eA : Fin (s + 1) ≃ A := (Fintype.equivFinOfCardEq (by simp [hAc])).symm
          let eB : Fin (s + 2) ≃ B := (Fintype.equivFinOfCardEq (by simp [hBc])).symm
          let e0 : Fin (s + 2) ≃ (insert u₀ A : Finset _) :=
            { toFun := Fin.cases ⟨u₀, Finset.mem_insert_self _ _⟩ (fun i => ⟨(eA i).1, Finset.mem_insert_of_mem (eA i).2⟩)
              invFun := fun x => if hx : x.1 = u₀ then 0 else (eA.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).succ
              left_inv := fun i => Fin.cases (by simp) (fun j => by have hne : (eA j).1 ≠ u₀ := fun h => h0A (h ▸ (eA j).2); simp [hne]) i
              right_inv := fun x => by
                by_cases hx : x.1 = u₀
                · simp [hx]; exact Subtype.ext hx.symm
                · simp [hx] }
          let e1 : Fin (s + 2) ≃ (insert u₁ A : Finset _) :=
            { toFun := Fin.cases ⟨u₁, Finset.mem_insert_self _ _⟩ (fun i => ⟨(eA i).1, Finset.mem_insert_of_mem (eA i).2⟩)
              invFun := fun x => if hx : x.1 = u₁ then 0 else (eA.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).succ
              left_inv := fun i => Fin.cases (by simp) (fun j => by have hne : (eA j).1 ≠ u₁ := fun h => h1A (h ▸ (eA j).2); simp [hne]) i
              right_inv := fun x => by
                by_cases hx : x.1 = u₁
                · simp [hx]; exact Subtype.ext hx.symm
                · simp [hx] }
          rw [blockDet_eq_det _ _ _ e0 eB, blockDet_eq_det _ _ _ e0 eB,
              blockDet_eq_det _ _ _ e1 eB, blockDet_eq_det _ _ _ e1 eB]
          congr 1
          · congr 1; ext i j
            have hy0 : (eB j).1 ≠ u₀ := fun h => h0B (h ▸ (eB j).2)
            have hy1 : (eB j).1 ≠ u₁ := fun h => h1B (h ▸ (eB j).2)
            refine Fin.cases ?_ (fun i' => by simp [e0, e1]) i
            simp [e0, e1, hLhat_u0_out _ hy0, hLhat_u1_out _ hy0 hy1]
          · congr 1; ext i j
            have hy0 : (eB j).1 ≠ u₀ := fun h => h0B (h ▸ (eB j).2)
            refine Fin.cases ?_ (fun i' => by simp [e0, e1]) i
            simp [e0, e1, hLhat_u0_in, hLhat_u1_in _ hy0]
        -- Check each of the 4 cyclic edges `(c, c + 1)` of `rawSwap col`!
        let c0 := col u₀
        let c1 := col u₁
        have hu0_in0 : u₀ ∈ colorClass col c0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hu1_in1 : u₁ ∈ colorClass col c1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hA_card : ((colorClass col c0).erase u₀).card = s + 1 := by
          rw [Finset.card_erase_of_mem hu0_in0, (mem_ord4Part.mp hord) c0]; omega
        have hB_card : ((colorClass col c1).erase u₁).card = s + 1 := by
          rw [Finset.card_erase_of_mem hu1_in1, (mem_ord4Part.mp hord) c1]; omega
        have hnot : ∀ (c : ZMod 4), c ≠ c0 → u₀ ∉ colorClass col c := fun c hc h =>
          hc ((Finset.mem_filter.mp h).2).symm
        have hnot1 : ∀ (c : ZMod 4), c ≠ c1 → u₁ ∉ colorClass col c := fun c hc h =>
          hc ((Finset.mem_filter.mp h).2).symm
        unfold g4Weight
        refine Finset.prod_eq_one fun c _ => ?_
        by_cases hpair01 : (c = c0 ∧ c + 1 = c1) ∨ (c = c1 ∧ c + 1 = c0)
        · rcases hpair01 with ⟨rfl, hc1⟩ | ⟨rfl, hc0⟩
          · rw [hc1, hcc.1, hcc.2.1]
            rw [hdet_u01 _ _ (fun h => hnot c1 hne01.symm (Finset.mem_erase.mp h).2) (Finset.notMem_erase _ _)
              (Finset.notMem_erase _ _) (fun h => hnot1 c0 hne01 (Finset.mem_erase.mp h).2) hB_card hA_card]
            exact hbad
          · rw [hc0, hcc.1, hcc.2.1, g_symm_finset' Lhat _ _ (by
              have h1 := (mem_ord4Part.mp hord_raw) c1
              have h2 := (mem_ord4Part.mp hord_raw) c0
              rw [hcc.1] at h2; rw [hcc.2.1] at h1; omega)]
            rw [hdet_u01 _ _ (fun h => hnot c1 hne01.symm (Finset.mem_erase.mp h).2) (Finset.notMem_erase _ _)
              (Finset.notMem_erase _ _) (fun h => hnot1 c0 hne01 (Finset.mem_erase.mp h).2) hB_card hA_card]
            exact hbad
        · -- Not the `{c0, c1}` edge: either `(c0, other)`, `(c1, other)`, or `(other, other)`!
          let d := c0 + c1 - c
          let d' := c0 + c1 - (c + 1)
          have hdd' : d = d' + 1 := by simp only [d, d']; ring
          have hcard_raw : ∀ x, (colorClass (rawSwap col) x).card = k := mem_ord4Part.mp hord_raw
          by_cases hc0 : c = c0
          · subst hc0
            have hne_c1 : c0 + 1 ≠ c1 := fun h => hpair01 (Or.inl ⟨rfl, h⟩)
            have hne_c0 : c0 + 1 ≠ c0 := by
              have : ∀ z : ZMod 4, z + 1 ≠ z := by decide
              exact this c0
            rw [hcc.1, hcc.2.2 (c0 + 1) hne_c0 hne_c1]
            have hd'_ne0 : c0 + c1 - (c0 + 1) ≠ c0 := by
              have : ∀ x y : ZMod 4, (y = x + 1 ∨ y = x + 3) → x + 1 ≠ y → x + y - (x + 1) ≠ x := by decide
              exact this c0 c1 hadj hne_c1
            have hd'_ne1 : c0 + c1 - (c0 + 1) ≠ c1 := by
              have : ∀ x y : ZMod 4, (y = x + 1 ∨ y = x + 3) → x + 1 ≠ y → x + y - (x + 1) ≠ y := by decide
              exact this c0 c1 hadj hne_c1
            rw [htwin_g _ _ (fun h => hnot c1 hne01.symm (Finset.mem_erase.mp h).2) (Finset.notMem_erase _ _)
              (hnot _ hd'_ne0) (hnot1 _ hd'_ne1) hB_card ((mem_ord4Part.mp hord) _)]
            rw [Finset.insert_erase hu1_in1]
            have h1 : c0 + c1 - (c0 + 1) = c1 - 1 := by ring
            rw [h1, g_symm_finset' Lhat _ _ (by rw [(mem_ord4Part.mp hord) c1, (mem_ord4Part.mp hord) (c1 - 1)])]
            simpa [sub_add_cancel] using hterm_orig (c1 - 1)
          · by_cases hc1 : c = c1
            · subst hc1
              have hne_c0 : c1 + 1 ≠ c0 := fun h => hpair01 (Or.inr ⟨rfl, h⟩)
              have hne_c1 : c1 + 1 ≠ c1 := by
                have : ∀ z : ZMod 4, z + 1 ≠ z := by decide
                exact this c1
              rw [hcc.2.1, hcc.2.2 (c1 + 1) hne_c0 hne_c1]
              have hd'_ne0 : c0 + c1 - (c1 + 1) ≠ c0 := by
                have : ∀ x y : ZMod 4, (y = x + 1 ∨ y = x + 3) → y + 1 ≠ x → x + y - (y + 1) ≠ x := by decide
                exact this c0 c1 hadj hne_c0
              have hd'_ne1 : c0 + c1 - (c1 + 1) ≠ c1 := by
                have : ∀ x y : ZMod 4, (y = x + 1 ∨ y = x + 3) → y + 1 ≠ x → x + y - (y + 1) ≠ y := by decide
                exact this c0 c1 hadj hne_c0
              rw [← htwin_g _ _ (Finset.notMem_erase _ _) (fun h => hnot1 c0 hne01 (Finset.mem_erase.mp h).2)
                (hnot _ hd'_ne0) (hnot1 _ hd'_ne1) hA_card ((mem_ord4Part.mp hord) _)]
              rw [Finset.insert_erase hu0_in0]
              have h1 : c0 + c1 - (c1 + 1) = c0 - 1 := by ring
              rw [h1, g_symm_finset' Lhat _ _ (by rw [(mem_ord4Part.mp hord) c0, (mem_ord4Part.mp hord) (c0 - 1)])]
              simpa [sub_add_cancel] using hterm_orig (c0 - 1)
            · by_cases hc1_0 : c + 1 = c0
              · rw [hc1_0, hcc.2.2 c hc0 hc1, hcc.1,
                  g_symm_finset' Lhat _ _ (by rw [← hcc.2.2 c hc0 hc1, ← hcc.1, hcard_raw, hcard_raw])]
                have hd_ne0 : c0 + c1 - c ≠ c0 := by
                  have : ∀ x y z : ZMod 4, (y = x + 1 ∨ y = x + 3) → z + 1 = x → z ≠ y → x + y - z ≠ x := by decide
                  exact this c0 c1 c hadj hc1_0 hc1
                have hd_ne1 : c0 + c1 - c ≠ c1 := by
                  have : ∀ x y z : ZMod 4, (y = x + 1 ∨ y = x + 3) → z + 1 = x → z ≠ y → x + y - z ≠ y := by decide
                  exact this c0 c1 c hadj hc1_0 hc1
                rw [htwin_g _ _ (fun h => hnot c1 hne01.symm (Finset.mem_erase.mp h).2) (Finset.notMem_erase _ _)
                  (hnot _ hd_ne0) (hnot1 _ hd_ne1) hB_card ((mem_ord4Part.mp hord) _), Finset.insert_erase hu1_in1]
                have h1 : c0 + c1 - c = c1 + 1 := by linear_combination -hc1_0
                rw [h1]; exact hterm_orig c1
              · by_cases hc1_1 : c + 1 = c1
                · rw [hc1_1, hcc.2.2 c hc0 hc1, hcc.2.1,
                    g_symm_finset' Lhat _ _ (by rw [← hcc.2.2 c hc0 hc1, ← hcc.2.1, hcard_raw, hcard_raw])]
                  have hd_ne0 : c0 + c1 - c ≠ c0 := by
                    have : ∀ x y z : ZMod 4, (y = x + 1 ∨ y = x + 3) → z + 1 = y → z ≠ x → x + y - z ≠ x := by decide
                    exact this c0 c1 c hadj hc1_1 hc0
                  have hd_ne1 : c0 + c1 - c ≠ c1 := by
                    have : ∀ x y z : ZMod 4, (y = x + 1 ∨ y = x + 3) → z + 1 = y → z ≠ x → x + y - z ≠ y := by decide
                    exact this c0 c1 c hadj hc1_1 hc0
                  rw [← htwin_g _ _ (Finset.notMem_erase _ _) (fun h => hnot1 c0 hne01 (Finset.mem_erase.mp h).2)
                    (hnot _ hd_ne0) (hnot1 _ hd_ne1) hA_card ((mem_ord4Part.mp hord) _), Finset.insert_erase hu0_in0]
                  have h1 : c0 + c1 - c = c0 + 1 := by linear_combination -hc1_1
                  rw [h1]; exact hterm_orig c0
                · rw [hcc.2.2 c hc0 hc1, hcc.2.2 (c + 1) hc1_0 hc1_1]
                  show blockDet (Matrix.of Lhat.adj) (colorClass col d) (colorClass col d') +
                    blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col d) (colorClass col d') = 1
                  rw [hdd', g_symm_finset' Lhat _ _ (by rw [(mem_ord4Part.mp hord) (d' + 1), (mem_ord4Part.mp hord) d'])]
                  exact hterm_orig d'
      -- Now canonicalize `rawSwap col` into `can4Part hk`:
      rcases canonD4_eq_affine hk (rawSwap col) with ⟨a, ha, hcan_eq⟩
      simp only [S_bad, S_adj, S, g4Cycles, Finset.mem_filter]
      refine ⟨⟨⟨canonD4_mem_can4Part hk hord_raw, ?_⟩, ?_⟩, ?_⟩
      · dsimp only [ι_bad]; rw [hcan_eq, g4Weight_comp_affine Lhat hord_raw a _ ha, hgw_raw]
      · simp only [ι_bad, hcan_eq, rawSwap, true_or, or_true, ↓reduceIte]
        have : ∀ (a x y b : ZMod 4), (a = 1 ∨ a = 3) → (y = x + 1 ∨ y = x + 3) →
            a * (y - b) = a * (x - b) + 1 ∨ a * (y - b) = a * (x - b) + 3 := by decide
        exact this a (col u₀) (col u₁) _ ha hadj
      · -- Show `det Lhat[B₂'' , B₁''] = 1`: `colorClass (ι_bad col) (ι_bad col u₁) \ {u₁} = B₁'` and `... u₀ \ {u₀} = B₂'`!
        have hcc_u1 : colorClass (ι_bad col) (ι_bad col u₁) = colorClass (rawSwap col) (col u₁) := by
          ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ι_bad, hcan_eq]
          have hu1_r : rawSwap col u₁ = col u₁ := by simp [rawSwap]
          rw [hu1_r]
          have : ∀ (a x y b : ZMod 4), (a = 1 ∨ a = 3) → (a * (x - b) = a * (y - b) ↔ x = y) := by decide
          exact this a _ _ _ ha
        have hcc_u0 : colorClass (ι_bad col) (ι_bad col u₀) = colorClass (rawSwap col) (col u₀) := by
          ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ι_bad, hcan_eq]
          have hu0_r : rawSwap col u₀ = col u₀ := by simp [rawSwap]
          rw [hu0_r]
          have : ∀ (a x y b : ZMod 4), (a = 1 ∨ a = 3) → (a * (x - b) = a * (y - b) ↔ x = y) := by decide
          exact this a _ _ _ ha
        rw [hcc_u1, hcc_u0, hcc.2.1, hcc.1]
        have hu1_not : u₁ ∉ (colorClass col (col u₀)).erase u₀ := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2; exact hne01 this.symm
        have hu0_not : u₀ ∉ (colorClass col (col u₁)).erase u₁ := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2; exact hne01 this
        rw [Finset.erase_insert hu1_not, Finset.erase_insert hu0_not]
        have hterm_01 : blockDet (Matrix.of Lhat.adj) (colorClass col (col u₀)) (colorClass col (col u₁)) +
            blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col (col u₀)) (colorClass col (col u₁)) = 1 := by
          have hterm : ∀ c : ZMod 4,
              blockDet (Matrix.of Lhat.adj) (colorClass col c) (colorClass col (c + 1)) +
              blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col c) (colorClass col (c + 1)) = 1 := fun c => by
            by_contra h0
            have hz : blockDet (Matrix.of Lhat.adj) (colorClass col c) (colorClass col (c + 1)) +
                blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col c) (colorClass col (c + 1)) = 0 := by
              generalize (blockDet (Matrix.of Lhat.adj) (colorClass col c) (colorClass col (c + 1)) +
                blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col c) (colorClass col (c + 1))) = z at h0 ⊢
              revert z h0; decide
            have hp0 : g4Weight Lhat col = 0 := Finset.prod_eq_zero (Finset.mem_univ c) hz
            rw [hp0] at hgw; exact zero_ne_one hgw
          rcases hadj with h | h
          · rw [h]; exact hterm (col u₀)
          · have h1 : col u₀ = col u₁ + 1 := by
              rw [h]
              have : ∀ z : ZMod 4, z = z + 3 + 1 := by decide
              exact this _
            rw [g_symm_finset' Lhat _ _ (by rw [(mem_ord4Part.mp hord) (col u₀), (mem_ord4Part.mp hord) (col u₁)]), h1]
            exact hterm (col u₁)
        have hu0_in : u₀ ∈ colorClass col (col u₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hu1_in : u₁ ∈ colorClass col (col u₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hA_card : ((colorClass col (col u₀)).erase u₀).card = s + 1 := by
          rw [Finset.card_erase_of_mem hu0_in, (mem_ord4Part.mp hord) (col u₀)]; omega
        have hB_card : ((colorClass col (col u₁)).erase u₁).card = s + 1 := by
          rw [Finset.card_erase_of_mem hu1_in, (mem_ord4Part.mp hord) (col u₁)]; omega
        rw [← Finset.insert_erase hu0_in, ← Finset.insert_erase hu1_in] at hterm_01
        rwa [hdet_u01 _ _ (Finset.notMem_erase _ _) hu1_not hu0_not (Finset.notMem_erase _ _) hA_card hB_card] at hterm_01
    · -- Involution: `ι_bad (ι_bad col) = col`!
      intro col hcol
      have hcan := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hcol).1).1).1
      rcases canonD4_eq_affine hk (rawSwap col) with ⟨a₁, ha₁, h1⟩
      rcases canonD4_eq_affine hk (rawSwap (ι_bad col)) with ⟨a₂, ha₂, h2⟩
      have hcan2 : ι_bad (ι_bad col) ∈ can4Part hk := by
        have hord := (Finset.mem_filter.mp hcan).1
        have hord_r : rawSwap (ι_bad col) ∈ ord4Part k := by
          dsimp only [ι_bad]; rw [h1, hraw_comm, hraw_inv]
          exact ord4Part_comp_affine hord a₁ _ ha₁
        exact canonD4_mem_can4Part hk hord_r
      have hcomp : ∀ v, ι_bad (ι_bad col) v = (a₂ * a₁) * (col v - (rawSwap col ⟨0, by omega⟩ + a₁ * rawSwap (ι_bad col) ⟨0, by omega⟩)) := by
        intro v
        have hstep : rawSwap (ι_bad col) v = a₁ * (col v - rawSwap col ⟨0, by omega⟩) := by
          dsimp only [ι_bad]; rw [h1, hraw_comm, hraw_inv]
        dsimp only [ι_bad]; rw [h2]; dsimp only; rw [hstep]
        rcases ha₁ with rfl | rfl
        · ring
        · have h3 : (3 : ZMod 4) * 3 = 1 := by decide
          calc a₂ * (3 * (col v - rawSwap col ⟨0, by omega⟩) - rawSwap (ι_bad col) ⟨0, by omega⟩)
              = a₂ * (3 * (col v - rawSwap col ⟨0, by omega⟩) - (3 * 3) * rawSwap (ι_bad col) ⟨0, by omega⟩) := by rw [h3, one_mul]
            _ = (a₂ * 3) * (col v - (rawSwap col ⟨0, by omega⟩ + 3 * rawSwap (ι_bad col) ⟨0, by omega⟩)) := by ring
      have ha12 : a₂ * a₁ = 1 ∨ a₂ * a₁ = 3 := by
        rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> decide
      exact canonD4_unique hk hcan hcan2 (a₂ * a₁) _ ha12 hcomp
    · -- Fixed-point-free: `ι_bad col ≠ col`!
      intro col hcol hEq
      have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hcol).1).2
      have hord := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hcol).1).1).1).1
      rcases canonD4_eq_affine hk (rawSwap col) with ⟨a, ha, h1⟩
      have heq_v : ∀ v, a * (rawSwap col v - rawSwap col ⟨0, by omega⟩) = col v := fun v => by
        have := congrFun hEq v; simpa [ι_bad, h1] using this
      have h0 := heq_v u₀
      have h1' := heq_v u₁
      simp only [rawSwap, true_or, or_true, ↓reduceIte] at h0 h1'
      have ha1 : a = 1 := by
        have hdiff : a * (col u₁ - col u₀) = col u₁ - col u₀ := by linear_combination h1' - h0
        rcases ha with rfl | rfl
        · rfl
        · exfalso; rcases hadj with h | h <;> rw [h] at hdiff <;> generalize col u₀ = z at hdiff <;> revert z hdiff <;> decide
      subst ha1
      have hb0 : rawSwap col ⟨0, by omega⟩ = 0 := by linear_combination -h0
      -- Pick any `v ∈ (colorClass col (col u₀)).erase u₀` (nonempty since `k = s + 2 ≥ 2`):
      have hu0_in : u₀ ∈ colorClass col (col u₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hne_er : ((colorClass col (col u₀)).erase u₀).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hu0_in, (mem_ord4Part.mp hord) (col u₀)]; omega)
      rcases hne_er with ⟨v, hv⟩
      have hv_ne0 : v ≠ u₀ := (Finset.mem_erase.mp hv).1
      have hv_c0 : col v = col u₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
      have hv_ne1 : v ≠ u₁ := fun h => by
        rw [h] at hv_c0; rcases hadj with h' | h' <;> rw [h'] at hv_c0 <;> generalize col u₀ = z at hv_c0 <;> revert z hv_c0 <;> decide
      have hv_eq := heq_v v
      simp only [rawSwap, hv_ne0, hv_ne1, or_self, ↓reduceIte, one_mul, hb0, sub_zero, hv_c0] at hv_eq
      have : col u₁ = col u₀ := by linear_combination hv_eq
      rcases hadj with h' | h' <;> rw [h'] at this <;> generalize col u₀ = z at this <;> revert z this <;> decide
  -- Therefore `S_adj \ S_bad` is nonempty!
  have hex_good : ∃ col ∈ S_adj, col ∉ S_bad := by
    by_contra hall; push Not at hall
    have heq : S_bad = S_adj := Finset.Subset.antisymm (Finset.filter_subset _ _) hall
    rw [heq, hS_adj_odd] at hS_bad_even
    exact one_ne_zero hS_bad_even
  rcases hex_good with ⟨col, hcol_adj, hcol_not_bad⟩
  have hS := (Finset.mem_filter.mp hcol_adj).1
  have hadj := (Finset.mem_filter.mp hcol_adj).2
  have hcan := (Finset.mem_filter.mp hS).1
  have hord := (Finset.mem_filter.mp hcan).1
  have hgw := (Finset.mem_filter.mp hS).2
  have hne01 : col u₀ ≠ col u₁ := by rcases hadj with h | h <;> rw [h] <;> generalize col u₀ = z <;> revert z <;> decide
  have hbad0 : blockDet (Matrix.of Lhat.adj) ((colorClass col (col u₁)).erase u₁) ((colorClass col (col u₀)).erase u₀) = 0 := by
    have hne : blockDet (Matrix.of Lhat.adj) ((colorClass col (col u₁)).erase u₁) ((colorClass col (col u₀)).erase u₀) ≠ 1 :=
      fun h => hcol_not_bad (Finset.mem_filter.mpr ⟨hcol_adj, h⟩)
    generalize blockDet (Matrix.of Lhat.adj) ((colorClass col (col u₁)).erase u₁) ((colorClass col (col u₀)).erase u₀) = z at hne ⊢
    revert z hne; decide
  have hterm : ∀ c : ZMod 4,
      blockDet (Matrix.of Lhat.adj) (colorClass col c) (colorClass col (c + 1)) +
      blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col c) (colorClass col (c + 1)) = 1 := fun c => by
    by_contra h0
    have hz : blockDet (Matrix.of Lhat.adj) (colorClass col c) (colorClass col (c + 1)) +
        blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col c) (colorClass col (c + 1)) = 0 := by
      generalize (blockDet (Matrix.of Lhat.adj) (colorClass col c) (colorClass col (c + 1)) +
        blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col c) (colorClass col (c + 1))) = z at h0 ⊢
      revert z h0; decide
    have hp0 : g4Weight Lhat col = 0 := Finset.prod_eq_zero (Finset.mem_univ c) hz
    rw [hp0] at hgw; exact zero_ne_one hgw
  -- Pull back the 4 blocks `(c0, c1, c3, c4)` from `Fin (4 * k)` to `Fin (4 * s + 6)`!
  let c0 := col u₀
  let c1 := col u₁
  let step : ZMod 4 := c1 - c0
  have hstep : step = 1 ∨ step = 3 := by
    rcases hadj with h | h <;> simp [step, c0, c1, h]
  let c3 : ZMod 4 := c1 + step
  let c4 : ZMod 4 := c0 - step
  have hdistinct : c0 ≠ c1 ∧ c0 ≠ c3 ∧ c0 ≠ c4 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧ c3 ≠ c4 := by
    dsimp only [c3, c4, step]
    have : ∀ x y : ZMod 4, (y = x + 1 ∨ y = x + 3) →
        x ≠ y ∧ x ≠ y + (y - x) ∧ x ≠ x - (y - x) ∧ y ≠ y + (y - x) ∧ y ≠ x - (y - x) ∧ y + (y - x) ≠ x - (y - x) := by decide
    exact this c0 c1 hadj
  let emb : Fin (4 * s + 6) ↪ Fin (4 * k) := ⟨fun v => ⟨v.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let B₁' : Finset (Fin (4 * s + 6)) := Finset.univ.filter (fun v => col (emb v) = c0)
  let B₂' : Finset (Fin (4 * s + 6)) := Finset.univ.filter (fun v => col (emb v) = c1)
  let B₃ : Finset (Fin (4 * s + 6)) := Finset.univ.filter (fun v => col (emb v) = c3)
  let B₄ : Finset (Fin (4 * s + 6)) := Finset.univ.filter (fun v => col (emb v) = c4)
  have hemb_ne0 : ∀ v, emb v ≠ u₀ := fun v h => by
    have hv := v.2; have hval : v.1 = 4 * s + 6 := congrArg Fin.val h; omega
  have hemb_ne1 : ∀ v, emb v ≠ u₁ := fun v h => by
    have hv := v.2; have hval : v.1 = 4 * s + 7 := congrArg Fin.val h; omega
  have hB1_img : B₁'.map emb = (colorClass col c0).erase u₀ := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, colorClass, B₁']
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨hemb_ne0 v, hv⟩
    · rintro ⟨hx0, hxc⟩
      have hx1 : x ≠ u₁ := fun h => hne01 (hxc.symm.trans (h ▸ rfl))
      have hlt : x.1 < 4 * s + 6 := by
        have : x.1 ≠ 4 * s + 6 := fun h => hx0 (Fin.ext h)
        have : x.1 ≠ 4 * s + 7 := fun h => hx1 (Fin.ext h); omega
      exact ⟨⟨x.1, hlt⟩, hxc, Fin.ext rfl⟩
  have hB2_img : B₂'.map emb = (colorClass col c1).erase u₁ := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, colorClass, B₂']
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨hemb_ne1 v, hv⟩
    · rintro ⟨hx1, hxc⟩
      have hx0 : x ≠ u₀ := fun h => hne01 ((h ▸ rfl : col x = c0).symm.trans hxc)
      have hlt : x.1 < 4 * s + 6 := by
        have : x.1 ≠ 4 * s + 6 := fun h => hx0 (Fin.ext h)
        have : x.1 ≠ 4 * s + 7 := fun h => hx1 (Fin.ext h); omega
      exact ⟨⟨x.1, hlt⟩, hxc, Fin.ext rfl⟩
  have hB3_img : B₃.map emb = colorClass col c3 := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, colorClass, B₃]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hxc
      have hx0 : x ≠ u₀ := fun h => hdistinct.2.1 ((h ▸ rfl : col x = c0).symm.trans hxc)
      have hx1 : x ≠ u₁ := fun h => hdistinct.2.2.2.1 ((h ▸ rfl : col x = c1).symm.trans hxc)
      have hlt : x.1 < 4 * s + 6 := by
        have : x.1 ≠ 4 * s + 6 := fun h => hx0 (Fin.ext h)
        have : x.1 ≠ 4 * s + 7 := fun h => hx1 (Fin.ext h); omega
      exact ⟨⟨x.1, hlt⟩, hxc, Fin.ext rfl⟩
  have hB4_img : B₄.map emb = colorClass col c4 := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, colorClass, B₄]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hxc
      have hx0 : x ≠ u₀ := fun h => hdistinct.2.2.1 ((h ▸ rfl : col x = c0).symm.trans hxc)
      have hx1 : x ≠ u₁ := fun h => hdistinct.2.2.2.2.1 ((h ▸ rfl : col x = c1).symm.trans hxc)
      have hlt : x.1 < 4 * s + 6 := by
        have : x.1 ≠ 4 * s + 6 := fun h => hx0 (Fin.ext h)
        have : x.1 ≠ 4 * s + 7 := fun h => hx1 (Fin.ext h); omega
      exact ⟨⟨x.1, hlt⟩, hxc, Fin.ext rfl⟩
  have hu0_in0 : u₀ ∈ colorClass col c0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hu1_in1 : u₁ ∈ colorClass col c1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hB1_card : B₁'.card = s + 1 := by
    rw [← Finset.card_map emb, hB1_img, Finset.card_erase_of_mem hu0_in0, (mem_ord4Part.mp hord) c0]; omega
  have hB2_card : B₂'.card = s + 1 := by
    rw [← Finset.card_map emb, hB2_img, Finset.card_erase_of_mem hu1_in1, (mem_ord4Part.mp hord) c1]; omega
  have hB3_card : B₃.card = s + 2 := by
    rw [← Finset.card_map emb, hB3_img, (mem_ord4Part.mp hord) c3]
  have hB4_card : B₄.card = s + 2 := by
    rw [← Finset.card_map emb, hB4_img, (mem_ord4Part.mp hord) c4]
  -- Helper: transport `blockDet` across `emb`:
  have hbd_map : ∀ (A B : Finset (Fin (4 * s + 6))), A.card = B.card →
      blockDet (Matrix.of L.adj) A B = blockDet (Matrix.of Lhat.adj) (A.map emb) (B.map emb) ∧
      blockDet (Matrix.of (fun u v => L.adj v u)) A B = blockDet (Matrix.of (fun u v => Lhat.adj v u)) (A.map emb) (B.map emb) := by
    intro A B hAB
    let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
    let eB : Fin A.card ≃ B := (Fintype.equivFinOfCardEq (by simp [hAB])).symm
    let eA' : Fin A.card ≃ A.map emb := eA.trans
      { toFun := fun x => ⟨emb x.1, Finset.mem_map_of_mem _ x.2⟩
        invFun := fun x => ⟨(Finset.mem_map.mp x.2).choose, (Finset.mem_map.mp x.2).choose_spec.1⟩
        left_inv := fun x => Subtype.ext (emb.injective (Finset.mem_map.mp (Finset.mem_map_of_mem emb x.2)).choose_spec.2)
        right_inv := fun x => Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2 }
    let eB' : Fin A.card ≃ B.map emb := eB.trans
      { toFun := fun x => ⟨emb x.1, Finset.mem_map_of_mem _ x.2⟩
        invFun := fun x => ⟨(Finset.mem_map.mp x.2).choose, (Finset.mem_map.mp x.2).choose_spec.1⟩
        left_inv := fun x => Subtype.ext (emb.injective (Finset.mem_map.mp (Finset.mem_map_of_mem emb x.2)).choose_spec.2)
        right_inv := fun x => Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2 }
    rw [blockDet_eq_det _ A B eA eB, blockDet_eq_det _ A B eA eB,
        blockDet_eq_det _ (A.map emb) (B.map emb) eA' eB', blockDet_eq_det _ (A.map emb) (B.map emb) eA' eB']
    exact ⟨by congr 1; ext i j; exact (hLhat_orig _ _).symm,
           by congr 1; ext i j; exact (hLhat_orig _ _).symm⟩
  -- Helper: adjacent `g(c_i, c_j) = 1` in `Lhat`!
  have hg_adj : ∀ (a b : ZMod 4), (b = a + 1 ∨ a = b + 1) →
      blockDet (Matrix.of Lhat.adj) (colorClass col a) (colorClass col b) +
      blockDet (Matrix.of (fun u v => Lhat.adj v u)) (colorClass col a) (colorClass col b) = 1 := by
    intro a b hab
    rcases hab with rfl | rfl
    · exact hterm a
    · rw [g_symm_finset' Lhat _ _ (by rw [(mem_ord4Part.mp hord) (b + 1), (mem_ord4Part.mp hord) b])]
      exact hterm b
  have h12_adj : c1 = c0 + 1 ∨ c0 = c1 + 1 := by
    have : ∀ x y : ZMod 4, (y = x + 1 ∨ y = x + 3) → (y = x + 1 ∨ x = y + 1) := by decide
    exact this c0 c1 hadj
  have h23_adj : c3 = c1 + 1 ∨ c1 = c3 + 1 := by
    dsimp only [c3, step]
    have : ∀ x y : ZMod 4, (y = x + 1 ∨ y = x + 3) → (y + (y - x) = y + 1 ∨ y = y + (y - x) + 1) := by decide
    exact this c0 c1 hadj
  have h34_adj : c4 = c3 + 1 ∨ c3 = c4 + 1 := by
    dsimp only [c3, c4, step]
    have : ∀ x y : ZMod 4, (y = x + 1 ∨ y = x + 3) → (x - (y - x) = y + (y - x) + 1 ∨ y + (y - x) = x - (y - x) + 1) := by decide
    exact this c0 c1 hadj
  have h41_adj : c0 = c4 + 1 ∨ c4 = c0 + 1 := by
    dsimp only [c4, step]
    have : ∀ x y : ZMod 4, (y = x + 1 ∨ y = x + 3) → (x = x - (y - x) + 1 ∨ x - (y - x) = x + 1) := by decide
    exact this c0 c1 hadj
  refine ⟨B₁', B₂', B₃, B₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hB1_card, hB2_card, hB3_card, hB4_card, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_filter.mpr fun v _ h1 h2 => hdistinct.1 (h1.symm.trans h2)
  · exact Finset.disjoint_filter.mpr fun v _ h1 h2 => hdistinct.2.1 (h1.symm.trans h2)
  · exact Finset.disjoint_filter.mpr fun v _ h1 h2 => hdistinct.2.2.1 (h1.symm.trans h2)
  · exact Finset.disjoint_filter.mpr fun v _ h1 h2 => hdistinct.2.2.2.1 (h1.symm.trans h2)
  · exact Finset.disjoint_filter.mpr fun v _ h1 h2 => hdistinct.2.2.2.2.1 (h1.symm.trans h2)
  · exact Finset.disjoint_filter.mpr fun v _ h1 h2 => hdistinct.2.2.2.2.2 (h1.symm.trans h2)
  · ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, B₁', B₂', B₃, B₄]
    dsimp only [c3, c4, step]
    have : ∀ x y z : ZMod 4, (y = x + 1 ∨ y = x + 3) → ((z = x ∨ z = y) ∨ z = y + (y - x)) ∨ z = x - (y - x) := by decide
    exact this c0 c1 (col (emb v)) hadj
  · -- `g(B₁', B₂') = 1`!
    rw [(hbd_map B₁' B₂' (by rw [hB1_card, hB2_card])).1, (hbd_map B₁' B₂' (by rw [hB1_card, hB2_card])).2,
        hB1_img, hB2_img]
    have h1 : blockDet (Matrix.of Lhat.adj) ((colorClass col c0).erase u₀) ((colorClass col c1).erase u₁) = 1 := by
      have hg := hg_adj c0 c1 h12_adj
      rw [← Finset.insert_erase hu0_in0, ← Finset.insert_erase hu1_in1] at hg
      have hu1_not : u₁ ∉ (colorClass col c0).erase u₀ := fun h => hne01 ((Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2).symm
      have hu0_not : u₀ ∉ (colorClass col c1).erase u₁ := fun h => hne01 ((Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2)
      rwa [hdet_u01 _ _ (Finset.notMem_erase _ _) hu1_not hu0_not (Finset.notMem_erase _ _)
        (by rw [← hB1_img, Finset.card_map, hB1_card]) (by rw [← hB2_img, Finset.card_map, hB2_card])] at hg
    have h2 : blockDet (Matrix.of (fun u v => Lhat.adj v u)) ((colorClass col c0).erase u₀) ((colorClass col c1).erase u₁) = 0 := by
      let e1 : Fin (s + 1) ≃ ((colorClass col c0).erase u₀ : Finset _) :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ← hB1_img, Finset.card_map, hB1_card])).symm
      let e2 : Fin (s + 1) ≃ ((colorClass col c1).erase u₁ : Finset _) :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ← hB2_img, Finset.card_map, hB2_card])).symm
      rw [blockDet_eq_det _ _ _ e1 e2]
      rw [blockDet_eq_det _ _ _ e2 e1] at hbad0
      rw [← Matrix.det_transpose]; exact hbad0
    rw [h1, h2, add_zero]
  · -- `g(B₃, B₄) = 1`!
    rw [(hbd_map B₃ B₄ (by rw [hB3_card, hB4_card])).1, (hbd_map B₃ B₄ (by rw [hB3_card, hB4_card])).2,
        hB3_img, hB4_img]
    exact hg_adj c3 c4 h34_adj
  · -- Condition (3): `AffColIndep` of `L[·, B₂']` on `B₃`!
    intro e₂
    let e₃ : Fin (s + 2) ≃ B₃ := (Fintype.equivFinOfCardEq (by simp [hB3_card])).symm
    refine affColIndep_of_augF2Mat_det_eq_one e₃ _ ?_
    have hg := hg_adj c3 c1 (Or.symm h23_adj)
    let e₃' : Fin (s + 2) ≃ colorClass col c3 := e₃.trans
      { toFun := fun x => ⟨emb x.1, by rw [← hB3_img]; exact Finset.mem_map_of_mem _ x.2⟩
        invFun := fun x => ⟨(Finset.mem_map.mp (hB3_img.symm ▸ x.2)).choose,
          (Finset.mem_map.mp (hB3_img.symm ▸ x.2)).choose_spec.1⟩
        left_inv := fun x => Subtype.ext (emb.injective
          (Finset.mem_map.mp (hB3_img.symm ▸ (hB3_img ▸ Finset.mem_map_of_mem emb x.2))).choose_spec.2)
        right_inv := fun x => Subtype.ext (Finset.mem_map.mp (hB3_img.symm ▸ x.2)).choose_spec.2 }
    let e₂' : Fin (s + 2) ≃ colorClass col c1 :=
      { toFun := Fin.cases ⟨u₁, hu1_in1⟩ (fun j => ⟨emb (e₂ j).1, by
          have hm : emb (e₂ j).1 ∈ (colorClass col c1).erase u₁ := by
            rw [← hB2_img]; exact Finset.mem_map_of_mem _ (e₂ j).2
          exact (Finset.mem_erase.mp hm).2⟩)
        invFun := fun y =>
          if hy : y.1 = u₁ then 0
          else
            have hm : y.1 ∈ B₂'.map emb := by rw [hB2_img]; exact Finset.mem_erase.mpr ⟨hy, y.2⟩
            (e₂.symm ⟨(Finset.mem_map.mp hm).choose, (Finset.mem_map.mp hm).choose_spec.1⟩).succ
        left_inv := fun j => Fin.cases (by simp) (fun i => by
          have hne : emb (e₂ i).1 ≠ u₁ := hemb_ne1 _
          dsimp only [Fin.cases_succ]
          rw [dif_neg hne]
          congr 1; apply e₂.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]
          have hm : emb (e₂ i).1 ∈ B₂'.map emb := by
            rw [hB2_img]; exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_erase.mp (hB2_img ▸ Finset.mem_map_of_mem emb (e₂ i).2)).2⟩
          exact emb.injective (Finset.mem_map.mp hm).choose_spec.2) j
        right_inv := fun y => by
          by_cases hy : y.1 = u₁
          · simp [hy]; exact Subtype.ext hy.symm
          · simp only [dif_neg hy, Fin.cases_succ, Equiv.apply_symm_apply]
            have hm : y.1 ∈ B₂'.map emb := by rw [hB2_img]; exact Finset.mem_erase.mpr ⟨hy, y.2⟩
            exact Subtype.ext (Finset.mem_map.mp hm).choose_spec.2 }
    rw [blockDet_eq_det _ _ _ e₃' e₂', blockDet_eq_det _ _ _ e₃' e₂'] at hg
    have hfirst0 : ((Matrix.of Lhat.adj).submatrix (fun i => (e₃' i).1) (fun j => (e₂' j).1)).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (s + 2)) fun i => ?_
      simp [e₃', e₂', hLhat_u1_in _ (hemb_ne0 _)]
    rw [hfirst0, zero_add] at hg
    have hM_eq : ((Matrix.of (fun u v => Lhat.adj v u)).submatrix (fun i => (e₃' i).1) (fun j => (e₂' j).1)) =
        Matrix.of (fun i j : Fin (s + 2) => if j = 0 then 1 else augF2Mat e₃ (fun j x => L.adj x.1 (e₂ j).1) i j + 1) := by
      ext i j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [e₃', e₂', hLhat_u1_out _ (hemb_ne0 _) (hemb_ne1 _)]
      · simp only [Matrix.submatrix_apply, Matrix.of_apply, e₃', Equiv.trans_apply, Equiv.coe_fn_mk, e₂', Fin.cases_succ,
          Fin.succ_ne_zero, ↓reduceIte, augF2Mat]
        rw [show Lhat.adj (emb (e₂ j').1) (emb (e₃ i).1) = L.adj (e₂ j').1 (e₃ i).1 from hLhat_orig _ _]
        have hne : (e₂ j').1 ≠ (e₃ i).1 := fun h => by
          have h1 := (Finset.mem_filter.mp (e₂ j').2).2
          have h2 := (Finset.mem_filter.mp (e₃ i).2).2
          rw [h] at h1; exact hdistinct.2.2.2.1 (h1.symm.trans h2)
        have hc := L.complete (e₂ j').1 (e₃ i).1 hne
        generalize L.adj (e₂ j').1 (e₃ i).1 = a at hc ⊢
        generalize L.adj (e₃ i).1 (e₂ j').1 = b at hc ⊢
        revert a b hc; decide
    rw [hM_eq, det_add_col0_to_rest_zmod2 _ (fun i => by simp [augF2Mat])] at hg
    exact hg
  · -- Condition (4): `AffColIndep` of `L[·, B₁']` on `B₄`!
    intro e₁
    let e₄ : Fin (s + 2) ≃ B₄ := (Fintype.equivFinOfCardEq (by simp [hB4_card])).symm
    refine affColIndep_of_augF2Mat_det_eq_one e₄ _ ?_
    have hg := hg_adj c4 c0 h41_adj
    let e₄' : Fin (s + 2) ≃ colorClass col c4 := e₄.trans
      { toFun := fun x => ⟨emb x.1, by rw [← hB4_img]; exact Finset.mem_map_of_mem _ x.2⟩
        invFun := fun x => ⟨(Finset.mem_map.mp (hB4_img.symm ▸ x.2)).choose,
          (Finset.mem_map.mp (hB4_img.symm ▸ x.2)).choose_spec.1⟩
        left_inv := fun x => Subtype.ext (emb.injective
          (Finset.mem_map.mp (hB4_img.symm ▸ (hB4_img ▸ Finset.mem_map_of_mem emb x.2))).choose_spec.2)
        right_inv := fun x => Subtype.ext (Finset.mem_map.mp (hB4_img.symm ▸ x.2)).choose_spec.2 }
    let e₁' : Fin (s + 2) ≃ colorClass col c0 :=
      { toFun := Fin.cases ⟨u₀, hu0_in0⟩ (fun j => ⟨emb (e₁ j).1, by
          have hm : emb (e₁ j).1 ∈ (colorClass col c0).erase u₀ := by
            rw [← hB1_img]; exact Finset.mem_map_of_mem _ (e₁ j).2
          exact (Finset.mem_erase.mp hm).2⟩)
        invFun := fun y =>
          if hy : y.1 = u₀ then 0
          else
            have hm : y.1 ∈ B₁'.map emb := by rw [hB1_img]; exact Finset.mem_erase.mpr ⟨hy, y.2⟩
            (e₁.symm ⟨(Finset.mem_map.mp hm).choose, (Finset.mem_map.mp hm).choose_spec.1⟩).succ
        left_inv := fun j => Fin.cases (by simp) (fun i => by
          have hne : emb (e₁ i).1 ≠ u₀ := hemb_ne0 _
          dsimp only [Fin.cases_succ]
          rw [dif_neg hne]
          congr 1; apply e₁.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]
          have hm : emb (e₁ i).1 ∈ B₁'.map emb := by
            rw [hB1_img]; exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_erase.mp (hB1_img ▸ Finset.mem_map_of_mem emb (e₁ i).2)).2⟩
          exact emb.injective (Finset.mem_map.mp hm).choose_spec.2) j
        right_inv := fun y => by
          by_cases hy : y.1 = u₀
          · simp [hy]; exact Subtype.ext hy.symm
          · simp only [dif_neg hy, Fin.cases_succ, Equiv.apply_symm_apply]
            have hm : y.1 ∈ B₁'.map emb := by rw [hB1_img]; exact Finset.mem_erase.mpr ⟨hy, y.2⟩
            exact Subtype.ext (Finset.mem_map.mp hm).choose_spec.2 }
    rw [blockDet_eq_det _ _ _ e₄' e₁', blockDet_eq_det _ _ _ e₄' e₁'] at hg
    have hfirst0 : ((Matrix.of Lhat.adj).submatrix (fun i => (e₄' i).1) (fun j => (e₁' j).1)).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (s + 2)) fun i => ?_
      simp [e₄', e₁', hLhat_u0_in]
    rw [hfirst0, zero_add] at hg
    have hM_eq : ((Matrix.of (fun u v => Lhat.adj v u)).submatrix (fun i => (e₄' i).1) (fun j => (e₁' j).1)) =
        Matrix.of (fun i j : Fin (s + 2) => if j = 0 then 1 else augF2Mat e₄ (fun j x => L.adj x.1 (e₁ j).1) i j + 1) := by
      ext i j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [e₄', e₁', hLhat_u0_out _ (hemb_ne0 _)]
      · simp only [Matrix.submatrix_apply, Matrix.of_apply, e₄', Equiv.trans_apply, Equiv.coe_fn_mk, e₁', Fin.cases_succ,
          Fin.succ_ne_zero, ↓reduceIte, augF2Mat]
        rw [show Lhat.adj (emb (e₁ j').1) (emb (e₄ i).1) = L.adj (e₁ j').1 (e₄ i).1 from hLhat_orig _ _]
        have hne : (e₁ j').1 ≠ (e₄ i).1 := fun h => by
          have h1 := (Finset.mem_filter.mp (e₁ j').2).2
          have h2 := (Finset.mem_filter.mp (e₄ i).2).2
          rw [h] at h1; exact hdistinct.2.2.1 (h1.symm.trans h2)
        have hc := L.complete (e₁ j').1 (e₄ i).1 hne
        generalize L.adj (e₁ j').1 (e₄ i).1 = a at hc ⊢
        generalize L.adj (e₄ i).1 (e₁ j').1 = b at hc ⊢
        revert a b hc; decide
    rw [hM_eq, det_add_col0_to_rest_zmod2 _ (fun i => by simp [augF2Mat])] at hg
    exact hg

end Lemma11

/-! ### Section 2: Lemma 1.2 — Pigeonhole Extraction of `v_* ∈ B₄` (ALL `s ≥ 1`) -/

section Lemma12

/-- For an `(n + 1) × (n + 1)` invertible matrix `M` over `ZMod 2` whose first column is `1` and
remaining columns are `A`, row `0` of `M⁻¹` is the unique nonzero vector `d` with `d ᵥ* A = 0` and
`∑ d = 1`, and for every `i`, `d i = (A.submatrix (Fin.succAbove i) id).det`! -/
private lemma zmod2_left_ker_minor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) (ZMod 2))
    (hdet : (Matrix.of (fun i j : Fin (n + 1) => Fin.cases (motive := fun _ => ZMod 2) (1 : ZMod 2) (fun c => A i c) j) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)).det = 1) :
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
      Matrix.of fun i j => Fin.cases (motive := fun _ => ZMod 2) (1 : ZMod 2) (fun c => A i c) j
    let d : Fin (n + 1) → ZMod 2 := fun i => M⁻¹ 0 i
    (∑ i, d i) = 1 ∧ (∀ c : Fin n, (∑ i, d i * A i c) = 0) ∧
    (∀ i : Fin (n + 1), d i = (A.submatrix (Fin.succAbove i) id).det) := by
  intro M d
  have hM_unit : IsUnit M.det := by rw [hdet]; exact isUnit_one
  have hinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_unit
  have hd_sum : (∑ i, d i) = 1 := by
    have h00 := congrArg (fun X => X 0 0) hinv_mul
    simpa [Matrix.mul_apply, Matrix.one_apply, d, M] using h00
  have hd_A : ∀ c : Fin n, (∑ i, d i * A i c) = 0 := fun c => by
    have h0c := congrArg (fun X => X 0 c.succ) hinv_mul
    simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.succ_ne_zero c).symm, d, M] using h0c
  refine ⟨hd_sum, hd_A, fun i => ?_⟩
  have hinv_adj : M⁻¹ = M.adjugate := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  rw [show d i = M⁻¹ 0 i from rfl, hinv_adj, Matrix.adjugate_apply]
  rw [Matrix.det_succ_row (M.updateRow i (Pi.single 0 1)) i]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · have hsign : (-1 : ZMod 2) ^ (i.1 + (0 : Fin (n + 1)).1) = 1 := by simp [char2_neg_eq (1 : ZMod 2)]
    rw [hsign, one_mul, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
    congr 1; ext r c
    simp [Matrix.submatrix_apply, M]
  · intro j _ hj
    rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma 1.2 (Pigeonhole Extraction of `v_* ∈ B₄` — ALL `s ≥ 1`):**
Given `s ≥ 1` and a 4-partition `(B₁', B₂', B₃, B₄)` from Lemma 1.1, extracts `vstar ∈ B₄`,
reference vertices `r₁ ∈ B₂'`, `r₂ ∈ B₄.erase vstar`, enumerations `eD₁ : Fin s ≃ B₂'.erase r₁` and
`eD₂ : Fin s ≃ (B₄.erase vstar).erase r₂`, and the unique nonzero left-kernel vectors
`c3_1, c3_2 : B₃ → ZMod 2` of `code_{S₁}|_{B₃}` and `code_{S₂}|_{B₃}` with:
1. `B₁'` is an `(s + 1)`-base of BOTH `S₁ := B₂'` and `S₂ := B₄.erase vstar`;
2. `c3_1 ≠ 0`, `c3_2 ≠ 0`, and **`c3_1 ≠ c3_2`**;
3. For every `x_* ∈ B₃`, deleting row `x_*` from `[1_{B₃} | T_{D_j}^{(j)}|_{B₃}]` has `det = c3_j x_*`;
4. `∑ x : B₃, c3_2 x * (L.adj x.1 vstar + L.adj x.1 r₂) = 1` (so `ε₂ = 1`). -/
theorem pigeonhole_extract_vstar {V : Type} [Fintype V] [DecidableEq V] {s : ℕ} (hs : 1 ≤ s)
    (L : Tournament V) (B₁' B₂' B₃ B₄ : Finset V)
    (h12 : Disjoint B₁' B₂') (h14 : Disjoint B₁' B₄) (h23 : Disjoint B₂' B₃) (h34 : Disjoint B₃ B₄)
    (hB1_card : B₁'.card = s + 1) (hB2_card : B₂'.card = s + 1)
    (hB3_card : B₃.card = s + 2) (hB4_card : B₄.card = s + 2)
    (hg12 : blockDet (Matrix.of L.adj) B₁' B₂' + blockDet (Matrix.of (fun u v => L.adj v u)) B₁' B₂' = 1)
    (hg34 : blockDet (Matrix.of L.adj) B₃ B₄ + blockDet (Matrix.of (fun u v => L.adj v u)) B₃ B₄ = 1)
    (hInd32 : ∀ e₂ : Fin (s + 1) ≃ B₂', AffColIndep (fun j (x : B₃) => L.adj x.1 (e₂ j).1))
    (hInd41 : ∀ e₁ : Fin (s + 1) ≃ B₁', AffColIndep (fun j (x : B₄) => L.adj x.1 (e₁ j).1)) :
    ∃ (vstar : V) (_ : vstar ∈ B₄)
      (r₁ : V) (_ : r₁ ∈ B₂') (eD₁ : Fin s ≃ (B₂'.erase r₁ : Finset V))
      (r₂ : V) (_ : r₂ ∈ B₄.erase vstar) (eD₂ : Fin s ≃ ((B₄.erase vstar).erase r₂ : Finset V))
      (c3_1 c3_2 : B₃ → ZMod 2),
      AffColIndep (fun j (x : B₁') => L.adj x.1 (eD₁ j).1 + L.adj x.1 r₁) ∧
      AffColIndep (fun j (x : B₁') => L.adj x.1 (eD₂ j).1 + L.adj x.1 r₂) ∧
      c3_1 ≠ 0 ∧ c3_2 ≠ 0 ∧ c3_1 ≠ c3_2 ∧
      (∑ x : B₃, c3_1 x) = 0 ∧ (∀ j : Fin s, (∑ x : B₃, c3_1 x * (L.adj x.1 (eD₁ j).1 + L.adj x.1 r₁)) = 0) ∧
      (∑ x : B₃, c3_2 x) = 0 ∧ (∀ j : Fin s, (∑ x : B₃, c3_2 x * (L.adj x.1 (eD₂ j).1 + L.adj x.1 r₂)) = 0) ∧
      (∀ (x : B₃) (eB3x : Fin (s + 1) ≃ (B₃.erase x.1 : Finset V)),
        (augF2Mat eB3x (fun j y => L.adj y.1 (eD₁ j).1 + L.adj y.1 r₁)).det = c3_1 x) ∧
      (∀ (x : B₃) (eB3x : Fin (s + 1) ≃ (B₃.erase x.1 : Finset V)),
        (augF2Mat eB3x (fun j y => L.adj y.1 (eD₂ j).1 + L.adj y.1 r₂)).det = c3_2 x) ∧
      (∑ x : B₃, c3_2 x * (L.adj x.1 vstar + L.adj x.1 r₂)) = 1 := by
  -- Part 1: Show `V_good := {v_* ∈ B₄ | g(B₁', B₄.erase v_*) = 1}` has cardinality `≥ 2`!
  let eB₁ : Fin (s + 1) ≃ B₁' := (Fintype.equivFinOfCardEq (by simp [hB1_card])).symm
  let eB₄ : Fin (s + 2) ≃ B₄ := (Fintype.equivFinOfCardEq (by simp [hB4_card])).symm
  let A : Matrix (Fin (s + 2)) (Fin (s + 1)) (ZMod 2) := Matrix.of fun i j => L.adj (eB₄ i).1 (eB₁ j).1
  let JA : Matrix (Fin (s + 2)) (Fin (s + 1)) (ZMod 2) := Matrix.of fun i j => A i j + 1
  have hM_A_det : (Matrix.of (fun i j : Fin (s + 2) => Fin.cases (motive := fun _ => ZMod 2) (1 : ZMod 2) (fun c => A i c) j) :
      Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2)).det = 1 :=
    augF2Mat_det_eq_one_of_affColIndep eB₄ (fun j x => L.adj x.1 (eB₁ j).1) (hInd41 eB₁)
  have hM_JA_det : (Matrix.of (fun i j : Fin (s + 2) => Fin.cases (motive := fun _ => ZMod 2) (1 : ZMod 2) (fun c => JA i c) j) :
      Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2)).det = 1 := by
    have hEq : (Matrix.of (fun i j : Fin (s + 2) => Fin.cases (motive := fun _ => ZMod 2) (1 : ZMod 2) (fun c => JA i c) j) :
        Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2)) =
        Matrix.of (fun i j : Fin (s + 2) => if j = 0 then (1 : ZMod 2) else
          (Matrix.of (fun i j : Fin (s + 2) => Fin.cases (motive := fun _ => ZMod 2) (1 : ZMod 2) (fun c => A i c) j) :
            Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2)) i j + 1) := by
      ext i j; refine Fin.cases (by simp) (fun c => by simp [JA]) j
    rw [hEq, det_add_col0_to_rest_zmod2 _ (fun i => by simp), hM_A_det]
  have hd_props := zmod2_left_ker_minor A hM_A_det
  have hdt_props := zmod2_left_ker_minor JA hM_JA_det
  let M_A : Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2) :=
    Matrix.of fun i j => Fin.cases (motive := fun _ => ZMod 2) 1 (fun c => A i c) j
  let M_JA : Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2) :=
    Matrix.of fun i j => Fin.cases (motive := fun _ => ZMod 2) 1 (fun c => JA i c) j
  let d : Fin (s + 2) → ZMod 2 := fun i => M_A⁻¹ 0 i
  let dt : Fin (s + 2) → ZMod 2 := fun i => M_JA⁻¹ 0 i
  -- `d + dt` has even weight (`∑ (d + dt) = 1 + 1 = 0`) and is nonzero (`(d + dt) ᵥ* A = 1 ≠ 0`)!
  have hddt_sum : (∑ i : Fin (s + 2), (d i + dt i)) = 0 := by
    rw [Finset.sum_add_distrib, hd_props.1, hdt_props.1]; decide
  have hddt_ne : ∃ i₀ : Fin (s + 2), d i₀ + dt i₀ = 1 := by
    have hcol0 : (∑ i : Fin (s + 2), (d i + dt i) * A i 0) = 1 := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, hd_props.2.1 0, zero_add]
      have h1 := hdt_props.2.1 0
      have hJA0 : (∑ i : Fin (s + 2), dt i * JA i 0) = (∑ i, dt i * A i 0) + (∑ i, dt i) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [JA, mul_add]
      rw [hJA0, hdt_props.1] at h1
      generalize (∑ i : Fin (s + 2), dt i * A i 0) = z at h1 ⊢; revert z h1; decide
    by_contra hall; push Not at hall
    have hz : (∑ i : Fin (s + 2), (d i + dt i) * A i 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hi0 : d i + dt i = 0 := by
          have : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
          exact this _ (hall i)
        rw [hi0, zero_mul]
    rw [hz] at hcol0; exact zero_ne_one hcol0
  -- Hence there exist TWO DISTINCT indices `i₁ ≠ i₂` in `Fin (s + 2)` with `d i + dt i = 1`!
  rcases hddt_ne with ⟨i₁, hi₁⟩
  have hex_i₂ : ∃ i₂ : Fin (s + 2), i₂ ≠ i₁ ∧ d i₂ + dt i₂ = 1 := by
    by_contra hno; push Not at hno
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), hi₁] at hddt_sum
    have hrest : (∑ i ∈ Finset.univ.erase i₁, (d i + dt i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hne := hno i (Finset.mem_erase.mp hi).1
        generalize d i + dt i = z at hne ⊢; revert z hne; decide
    rw [hrest, add_zero] at hddt_sum; exact one_ne_zero hddt_sum
  rcases hex_i₂ with ⟨i₂, hi12, hi₂⟩
  -- For any `i : Fin (s + 2)`, `d i + dt i = g(B₁', B₄.erase (eB₄ i))`!
  have hg_erase : ∀ i : Fin (s + 2),
      blockDet (Matrix.of L.adj) B₁' (B₄.erase (eB₄ i).1) +
      blockDet (Matrix.of (fun u v => L.adj v u)) B₁' (B₄.erase (eB₄ i).1) = d i + dt i := fun i => by
    let e4i : Fin (s + 1) ≃ (B₄.erase (eB₄ i).1 : Finset V) :=
      { toFun := fun j => ⟨(eB₄ (i.succAbove j)).1,
          Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne i j (eB₄.injective (Subtype.ext h)), (eB₄ _).2⟩⟩
        invFun := fun v =>
          have hne : eB₄.symm ⟨v.1, (Finset.mem_erase.mp v.2).2⟩ ≠ i := fun h =>
            (Finset.mem_erase.mp v.2).1 (by have := congrArg (fun k => (eB₄ k).1) h; simpa using this)
          (Fin.exists_succAbove_eq hne).choose
        left_inv := fun j => by
          dsimp only
          apply Fin.succAbove_right_injective (p := i)
          rw [show ∀ (a : Fin (s + 2)) (ha : a ≠ i), i.succAbove (Fin.exists_succAbove_eq ha).choose = a from
            fun _ ha => (Fin.exists_succAbove_eq ha).choose_spec]
          · simp
          · simpa using Fin.succAbove_ne i j
        right_inv := fun v => by
          dsimp only
          have hne : eB₄.symm ⟨v.1, (Finset.mem_erase.mp v.2).2⟩ ≠ i := fun h =>
            (Finset.mem_erase.mp v.2).1 (by have := congrArg (fun k => (eB₄ k).1) h; simpa using this)
          have hspec := (Fin.exists_succAbove_eq hne).choose_spec
          apply Subtype.ext; have := congrArg (fun k => (eB₄ k).1) hspec; simpa using this }
    rw [blockDet_eq_det _ B₁' _ eB₁ e4i, blockDet_eq_det _ B₁' _ eB₁ e4i]
    have hd_eq : d i = (A.submatrix (Fin.succAbove i) id).det := hd_props.2.2 i
    have hdt_eq : dt i = (JA.submatrix (Fin.succAbove i) id).det := hdt_props.2.2 i
    rw [hd_eq, hdt_eq]
    have h1 : ((Matrix.of L.adj).submatrix (fun r => (eB₁ r).1) (fun c => (e4i c).1)).det =
        (JA.submatrix (Fin.succAbove i) id).det := by
      rw [← Matrix.det_transpose]; congr 1; ext r c
      simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply, JA, A, e4i, Equiv.coe_fn_mk, id_eq]
      have hne : (eB₁ c).1 ≠ (eB₄ (i.succAbove r)).1 := fun h =>
        Finset.disjoint_left.mp h14 (eB₁ c).2 (h ▸ (eB₄ _).2)
      have hc := L.complete (eB₁ c).1 (eB₄ (i.succAbove r)).1 hne
      have : ∀ a b : ZMod 2, a + b = 1 → a = b + 1 := by decide
      exact this _ _ hc
    have h2 : ((Matrix.of (fun u v => L.adj v u)).submatrix (fun r => (eB₁ r).1) (fun c => (e4i c).1)).det =
        (A.submatrix (Fin.succAbove i) id).det := by
      rw [← Matrix.det_transpose]; congr 1
    rw [h1, h2, add_comm]
  -- Part 2: Construct `c3_1` on `B₃` and show the `s + 2` vectors `c3_2(b)` (`b ∈ B₄`) are pairwise distinct!
  let eB₃ : Fin (s + 2) ≃ B₃ := (Fintype.equivFinOfCardEq (by simp [hB3_card])).symm
  -- Pick reference `r₁ ∈ B₂'` and construct `eD₁ : Fin s ≃ B₂'.erase r₁`:
  let eB₂ : Fin (s + 1) ≃ B₂' := (Fintype.equivFinOfCardEq (by simp [hB2_card])).symm
  let r₁ : V := (eB₂ 0).1
  have hr₁ : r₁ ∈ B₂' := (eB₂ 0).2
  let eD₁ : Fin s ≃ (B₂'.erase r₁ : Finset V) :=
    { toFun := fun j => ⟨(eB₂ j.succ).1, Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero j (eB₂.injective (Subtype.ext h)), (eB₂ _).2⟩⟩
      invFun := fun v => (eB₂.symm ⟨v.1, (Finset.mem_erase.mp v.2).2⟩).pred (fun h =>
        (Finset.mem_erase.mp v.2).1 (by have := congrArg (fun k => (eB₂ k).1) h; simpa [r₁] using this))
      left_inv := fun j => by simp
      right_inv := fun v => by
        apply Subtype.ext
        have h := Fin.succ_pred (eB₂.symm ⟨v.1, (Finset.mem_erase.mp v.2).2⟩) (fun h =>
          (Finset.mem_erase.mp v.2).1 (by have := congrArg (fun k => (eB₂ k).1) h; simpa [r₁] using this))
        have := congrArg (fun k => (eB₂ k).1) h; simpa using this }
  -- Invertible `(s + 2) × (s + 2)` matrix `M₁_full = [1 | T_{D₁}^{(1)} | L[·, r₁]]` on `B₃`:
  have hInd_M1 : AffColIndep (fun (k : Fin (s + 1)) (x : B₃) =>
      Fin.lastCases (L.adj x.1 r₁) (fun j => L.adj x.1 (eD₁ j).1 + L.adj x.1 r₁) k) := by
    have h0 := hInd32 eB₂
    intro c α hrel
    let c' : Fin (s + 1) → ZMod 2 := Fin.cases (c (Fin.last s) + ∑ j : Fin s, c j.castSucc) (fun j => c j.castSucc)
    have hrel' : ∀ x : B₃, (∑ k : Fin (s + 1), c' k * L.adj x.1 (eB₂ k).1) + α = 0 := fun x => by
      have hx := hrel x
      dsimp only at hx
      rw [Fin.sum_univ_castSucc, Fin.lastCases_last] at hx
      rw [Fin.sum_univ_succ]; simp only [c', Fin.cases_zero, Fin.cases_succ, show (eB₂ 0).1 = r₁ from rfl]
      have hsum : (∑ j : Fin s, c j.castSucc * Fin.lastCases (L.adj x.1 r₁)
          (fun j => L.adj x.1 (eD₁ j).1 + L.adj x.1 r₁) j.castSucc) =
          (∑ j : Fin s, c j.castSucc * L.adj x.1 (eB₂ j.succ).1) +
          (∑ j : Fin s, c j.castSucc) * L.adj x.1 r₁ := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [Fin.lastCases_castSucc, eD₁, Equiv.coe_fn_mk]; ring
      rw [hsum] at hx
      calc _ = ((∑ j : Fin s, c j.castSucc * L.adj x.1 (eB₂ j.succ).1) +
            (∑ j : Fin s, c j.castSucc) * L.adj x.1 r₁ + c (Fin.last s) * L.adj x.1 r₁) + α := by ring
        _ = 0 := hx
    rcases h0 c' α hrel' with ⟨hc'0, hα0⟩
    refine ⟨fun k => Fin.lastCases ?_ (fun j => by simpa [c'] using hc'0 j.succ) k, hα0⟩
    have h0' := hc'0 0
    simp only [c', Fin.cases_zero] at h0'
    have hsum0 : (∑ j : Fin s, c j.castSucc) = 0 := Finset.sum_eq_zero fun j _ => by simpa [c'] using hc'0 j.succ
    rwa [hsum0, add_zero] at h0'
  let M₁_full : Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2) :=
    augF2Mat eB₃ (fun k x => Fin.lastCases (L.adj x.1 r₁) (fun j => L.adj x.1 (eD₁ j).1 + L.adj x.1 r₁) k)
  have hM1_det : M₁_full.det = 1 := augF2Mat_det_eq_one_of_affColIndep eB₃ _ hInd_M1
  have hM1_unit : IsUnit M₁_full.det := by rw [hM1_det]; exact isUnit_one
  let c3_1 : B₃ → ZMod 2 := fun x => M₁_full⁻¹ (Fin.last (s + 1)) (eB₃.symm x)
  have hc1_inv : M₁_full⁻¹ * M₁_full = 1 := Matrix.nonsing_inv_mul M₁_full hM1_unit
  have hc1_sum : (∑ x : B₃, c3_1 x) = 0 := by
    rw [← Equiv.sum_comp eB₃]
    have h0 := congrArg (fun X => X (Fin.last (s + 1)) 0) hc1_inv
    have hne : (Fin.last (s + 1) : Fin (s + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
    simpa [Matrix.mul_apply, Matrix.one_apply, hne, c3_1, M₁_full, augF2Mat] using h0
  have hc1_orth : ∀ j : Fin s, (∑ x : B₃, c3_1 x * (L.adj x.1 (eD₁ j).1 + L.adj x.1 r₁)) = 0 := fun j => by
    rw [← Equiv.sum_comp eB₃]
    have hj := congrArg (fun X => X (Fin.last (s + 1)) j.castSucc.succ) hc1_inv
    have hne : (Fin.last (s + 1) : Fin (s + 2)) ≠ j.castSucc.succ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simpa [Matrix.mul_apply, Matrix.one_apply, hne, c3_1, M₁_full, augF2Mat] using hj
  have hc1_r1 : (∑ x : B₃, c3_1 x * L.adj x.1 r₁) = 1 := by
    rw [← Equiv.sum_comp eB₃]
    have hl := congrArg (fun X => X (Fin.last (s + 1)) (Fin.last s).succ) hc1_inv
    simp only [Matrix.mul_apply, Matrix.one_apply] at hl
    have hlast : (Fin.last (s + 1) : Fin (s + 2)) = (Fin.last s).succ := rfl
    rw [if_pos hlast] at hl
    have hcol : ∀ k : Fin (s + 2), M₁_full k (Fin.last s).succ = L.adj (eB₃ k).1 r₁ := fun k => by
      simp only [M₁_full, augF2Mat, Matrix.of_apply, Fin.cases_succ, Fin.lastCases_last]
    simp_rw [hcol] at hl
    simpa only [c3_1, Equiv.symm_apply_apply] using hl
  have hc1_ne : c3_1 ≠ 0 := fun h => by simp [h] at hc1_r1
  have hc1_minor : ∀ (x : B₃) (eB3x : Fin (s + 1) ≃ (B₃.erase x.1 : Finset V)),
      (augF2Mat eB3x (fun j y => L.adj y.1 (eD₁ j).1 + L.adj y.1 r₁)).det = c3_1 x := by
    intro x eB3x
    let ix := eB₃.symm x
    have hinv_adj : M₁_full⁻¹ = M₁_full.adjugate := by rw [Matrix.inv_def, hM1_det, Ring.inverse_one, one_smul]
    have hc_eq : c3_1 x = (M₁_full.submatrix (Fin.succAbove ix) Fin.castSucc).det := by
      change M₁_full⁻¹ (Fin.last (s + 1)) ix = _
      rw [hinv_adj, Matrix.adjugate_apply, Matrix.det_succ_row (M₁_full.updateRow ix (Pi.single (Fin.last (s + 1)) 1)) ix]
      rw [Finset.sum_eq_single (Fin.last (s + 1))]
      · have hsign : (-1 : ZMod 2) ^ (ix.1 + (Fin.last (s + 1) : Fin (s + 2)).1) = 1 := by simp [char2_neg_eq (1 : ZMod 2)]
        rw [hsign, one_mul, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
        congr 1; ext r c
        simp [Matrix.submatrix_apply, Fin.succAbove_last]
      · intro j _ hj; rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hc_eq]
    let ePerm : Fin (s + 1) ≃ Fin (s + 1) :=
      { toFun := fun i => eB3x.symm ⟨(eB₃ (ix.succAbove i)).1,
          Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne ix i (by
            have h' : eB₃ (ix.succAbove i) = x := Subtype.ext h
            have := congrArg eB₃.symm h'; simpa [ix] using this), (eB₃ _).2⟩⟩
        invFun := fun i =>
          have hne : eB₃.symm ⟨(eB3x i).1, (Finset.mem_erase.mp (eB3x i).2).2⟩ ≠ ix := fun h =>
            (Finset.mem_erase.mp (eB3x i).2).1 (by
              have := congrArg (fun k => (eB₃ k).1) h; simpa [ix] using this)
          (Fin.exists_succAbove_eq hne).choose
        left_inv := fun i => by
          dsimp only
          apply Fin.succAbove_right_injective (p := ix)
          rw [show ∀ (a : Fin (s + 2)) (ha : a ≠ ix), ix.succAbove (Fin.exists_succAbove_eq ha).choose = a from
            fun _ ha => (Fin.exists_succAbove_eq ha).choose_spec]
          · simp
          · simpa using Fin.succAbove_ne ix i
        right_inv := fun i => by
          dsimp only
          have hne : eB₃.symm ⟨(eB3x i).1, (Finset.mem_erase.mp (eB3x i).2).2⟩ ≠ ix := fun h =>
            (Finset.mem_erase.mp (eB3x i).2).1 (by
              have := congrArg (fun k => (eB₃ k).1) h; simpa [ix] using this)
          have hspec := (Fin.exists_succAbove_eq hne).choose_spec
          apply eB3x.injective; apply Subtype.ext
          have := congrArg (fun k => (eB₃ k).1) hspec; simpa using this }
    rw [← det_submatrix_equiv_char2 ePerm (Equiv.refl _)]
    congr 1; ext i j
    refine Fin.cases (by simp [augF2Mat, M₁_full]) (fun c => ?_) j
    simp [augF2Mat, M₁_full, ePerm, Fin.castSucc_succ]
  -- Now set up `M_B4` on `B₃` using reference `b₀ := eB₄ 0` (`g(B₃, B₄) = 1`)!
  let b₀ : V := (eB₄ 0).1
  have hb₀ : b₀ ∈ B₄ := (eB₄ 0).2
  let eB4_rest : Fin (s + 1) ≃ (B₄.erase b₀ : Finset V) :=
    { toFun := fun j => ⟨(eB₄ j.succ).1, Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero j (eB₄.injective (Subtype.ext h)), (eB₄ _).2⟩⟩
      invFun := fun v => (eB₄.symm ⟨v.1, (Finset.mem_erase.mp v.2).2⟩).pred (fun h =>
        (Finset.mem_erase.mp v.2).1 (by have := congrArg (fun k => (eB₄ k).1) h; simpa [b₀] using this))
      left_inv := fun j => by simp
      right_inv := fun v => by
        apply Subtype.ext
        have h := Fin.succ_pred (eB₄.symm ⟨v.1, (Finset.mem_erase.mp v.2).2⟩) (fun h =>
          (Finset.mem_erase.mp v.2).1 (by have := congrArg (fun k => (eB₄ k).1) h; simpa [b₀] using this))
        have := congrArg (fun k => (eB₄ k).1) h; simpa using this }
  have hInd_B4 : AffColIndep (fun (j : Fin (s + 1)) (x : B₃) => L.adj x.1 (eB4_rest j).1 + L.adj x.1 b₀) :=
    affColIndep_of_gInd_eq_one L B₃ B₄ h34 hB3_card hB4_card hg34 b₀ hb₀ eB4_rest
  let M4 : Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2) :=
    augF2Mat eB₃ (fun j x => L.adj x.1 (eB4_rest j).1 + L.adj x.1 b₀)
  have hM4_det : M4.det = 1 := augF2Mat_det_eq_one_of_affColIndep eB₃ _ hInd_B4
  have hM4_unit : IsUnit M4.det := by rw [hM4_det]; exact isUnit_one
  have hM4_inv : M4⁻¹ * M4 = 1 := Matrix.nonsing_inv_mul M4 hM4_unit
  -- Define `cvec : Fin (s + 2) → B₃ → ZMod 2`:
  -- `cvec 0 x := ∑ j : Fin (s + 1), M4⁻¹ j.succ (eB₃.symm x)` and `cvec j.succ x := M4⁻¹ j.succ (eB₃.symm x)`!
  let cvec : Fin (s + 2) → B₃ → ZMod 2 := fun i x =>
    Fin.cases (∑ j : Fin (s + 1), M4⁻¹ j.succ (eB₃.symm x)) (fun j => M4⁻¹ j.succ (eB₃.symm x)) i
  -- Prove `cvec` is INJECTIVE (so `cvec i₁ ≠ cvec i₂`, hence at least one of `i₁, i₂` has `cvec i ≠ c3_1`!)
  have hcvec_inj : Function.Injective cvec := by
    intro a b hab
    -- Rows of `M4⁻¹` are linearly independent: `u ᵥ* M4⁻¹ = 0 ⇒ u = 0`!
    have hli : ∀ u : Fin (s + 2) → ZMod 2, (∀ x : B₃, (∑ k : Fin (s + 2), u k * M4⁻¹ k (eB₃.symm x)) = 0) → u = 0 := by
      intro u hu
      have hmul : u ᵥ* M4⁻¹ = 0 := by
        funext r; have hr := hu (eB₃ r); simpa [Matrix.vecMul, dotProduct] using hr
      have h0 := congrArg (· ᵥ* M4) hmul
      rwa [Matrix.vecMul_vecMul, hM4_inv, Matrix.vecMul_one, Matrix.zero_vecMul] at h0
    by_contra hne
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact hne rfl
      | succ b' =>
        let u : Fin (s + 2) → ZMod 2 := Fin.cases 0 (fun j => if j = b' then 0 else 1)
        have hu0 : u = 0 := hli u fun x => by
          have hx := congrFun hab x
          simp only [cvec, Fin.cases_zero, Fin.cases_succ] at hx
          rw [Fin.sum_univ_succ]; simp only [u, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b')]
          simp only [↓reduceIte, zero_mul, zero_add]
          have hsum : (∑ j ∈ Finset.univ.erase b', (if j = b' then (0 : ZMod 2) else 1) * M4⁻¹ j.succ (eB₃.symm x)) =
              (∑ j : Fin (s + 1), M4⁻¹ j.succ (eB₃.symm x)) + M4⁻¹ b'.succ (eB₃.symm x) := by
            rw [← Finset.add_sum_erase _ (fun j => M4⁻¹ j.succ (eB₃.symm x)) (Finset.mem_univ b')]
            have her : (∑ j ∈ Finset.univ.erase b', (if j = b' then (0 : ZMod 2) else 1) * M4⁻¹ j.succ (eB₃.symm x)) =
                ∑ j ∈ Finset.univ.erase b', M4⁻¹ j.succ (eB₃.symm x) :=
              Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
            rw [her]
            have : ∀ p q : ZMod 2, q = p + q + p := by decide
            exact this _ _
          rw [hsum, hx]; exact char2_add_self _
        let j_other : Fin (s + 1) := if b'.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hj_ne : j_other ≠ b' := by
          dsimp [j_other]; split_ifs with h
          · intro heq; have := congrArg Fin.val heq; simp at this; omega
          · intro heq; have := congrArg Fin.val heq; simp at this; omega
        have hu_j := congrFun hu0 j_other.succ
        simp [u, hj_ne] at hu_j
    | succ a' =>
      induction b using Fin.cases with
      | zero =>
        let u : Fin (s + 2) → ZMod 2 := Fin.cases 0 (fun j => if j = a' then 0 else 1)
        have hu0 : u = 0 := hli u fun x => by
          have hx := (congrFun hab x).symm
          simp only [cvec, Fin.cases_zero, Fin.cases_succ] at hx
          rw [Fin.sum_univ_succ]; simp only [u, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a')]
          simp only [↓reduceIte, zero_mul, zero_add]
          have hsum : (∑ j ∈ Finset.univ.erase a', (if j = a' then (0 : ZMod 2) else 1) * M4⁻¹ j.succ (eB₃.symm x)) =
              (∑ j : Fin (s + 1), M4⁻¹ j.succ (eB₃.symm x)) + M4⁻¹ a'.succ (eB₃.symm x) := by
            rw [← Finset.add_sum_erase _ (fun j => M4⁻¹ j.succ (eB₃.symm x)) (Finset.mem_univ a')]
            have her : (∑ j ∈ Finset.univ.erase a', (if j = a' then (0 : ZMod 2) else 1) * M4⁻¹ j.succ (eB₃.symm x)) =
                ∑ j ∈ Finset.univ.erase a', M4⁻¹ j.succ (eB₃.symm x) :=
              Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
            rw [her]
            have : ∀ p q : ZMod 2, q = p + q + p := by decide
            exact this _ _
          rw [hsum, hx]; exact char2_add_self _
        let j_other : Fin (s + 1) := if a'.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hj_ne : j_other ≠ a' := by
          dsimp [j_other]; split_ifs with h
          · intro heq; have := congrArg Fin.val heq; simp at this; omega
          · intro heq; have := congrArg Fin.val heq; simp at this; omega
        have hu_j := congrFun hu0 j_other.succ
        simp [u, hj_ne] at hu_j
      | succ b' =>
        have hab' : a' ≠ b' := fun h => hne (by rw [h])
        let u : Fin (s + 2) → ZMod 2 := Pi.single a'.succ 1 + Pi.single b'.succ 1
        have hu0 : u = 0 := hli u fun x => by
          have hx := congrFun hab x
          simp only [cvec, Fin.cases_succ] at hx
          simp only [u, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hx]
          exact char2_add_self _
        have hu_a := congrFun hu0 a'.succ
        have hne_s : a'.succ ≠ b'.succ := fun h => hab' (Fin.succ_injective _ h)
        simp [u, hne_s] at hu_a
  -- Pick `i_star ∈ {i₁, i₂}` with `cvec i_star ≠ c3_1`!
  have hex_star : ∃ i_star : Fin (s + 2), d i_star + dt i_star = 1 ∧ cvec i_star ≠ c3_1 := by
    by_cases h1 : cvec i₁ ≠ c3_1
    · exact ⟨i₁, hi₁, h1⟩
    · push Not at h1
      exact ⟨i₂, hi₂, fun h2 => hi12 (hcvec_inj (h2.trans h1.symm))⟩
  rcases hex_star with ⟨i_star, hi_good, hc_diff⟩
  let vstar : V := (eB₄ i_star).1
  have hvstar : vstar ∈ B₄ := (eB₄ i_star).2
  -- Pick reference `r₂ ∈ B₄.erase vstar` and `eD₂ : Fin s ≃ (B₄.erase vstar).erase r₂`!
  have hS2_card : (B₄.erase vstar).card = s + 1 := by rw [Finset.card_erase_of_mem hvstar, hB4_card]; omega
  let eS2 : Fin (s + 1) ≃ (B₄.erase vstar : Finset V) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS2_card])).symm
  let r₂ : V := (eS2 0).1
  have hr₂ : r₂ ∈ B₄.erase vstar := (eS2 0).2
  let eD₂ : Fin s ≃ ((B₄.erase vstar).erase r₂ : Finset V) :=
    { toFun := fun j => ⟨(eS2 j.succ).1, Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero j (eS2.injective (Subtype.ext h)), (eS2 _).2⟩⟩
      invFun := fun v => (eS2.symm ⟨v.1, (Finset.mem_erase.mp v.2).2⟩).pred (fun h =>
        (Finset.mem_erase.mp v.2).1 (by have := congrArg (fun k => (eS2 k).1) h; simpa [r₂] using this))
      left_inv := fun j => by simp
      right_inv := fun v => by
        apply Subtype.ext
        have h := Fin.succ_pred (eS2.symm ⟨v.1, (Finset.mem_erase.mp v.2).2⟩) (fun h =>
          (Finset.mem_erase.mp v.2).1 (by have := congrArg (fun k => (eS2 k).1) h; simpa [r₂] using this))
        have := congrArg (fun k => (eS2 k).1) h; simpa using this }
  let c3_2 : B₃ → ZMod 2 := cvec i_star
  have hM4_row_sum : ∀ j : Fin (s + 1), (∑ x : B₃, M4⁻¹ j.succ (eB₃.symm x)) = 0 := fun j => by
    rw [← Equiv.sum_comp eB₃]
    have h0 := congrArg (fun X => X j.succ 0) hM4_inv
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_ne_zero, M4, augF2Mat] using h0
  have hM4_row_col : ∀ j k : Fin (s + 1),
      (∑ x : B₃, M4⁻¹ j.succ (eB₃.symm x) * (L.adj x.1 (eB4_rest k).1 + L.adj x.1 b₀)) = if j = k then 1 else 0 := fun j k => by
    rw [← Equiv.sum_comp eB₃]
    have hjk := congrArg (fun X => X j.succ k.succ) hM4_inv
    simpa [Matrix.mul_apply, Matrix.one_apply, M4, augF2Mat] using hjk
  have hc2_sum : (∑ x : B₃, c3_2 x) = 0 := by
    dsimp only [c3_2, cvec]
    refine Fin.cases ?_ (fun j => hM4_row_sum j) i_star
    simp only [Fin.cases_zero]
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => hM4_row_sum j
  have hc2_diff : ∀ (u w : V), u ∈ B₄ → w ∈ B₄ →
      (∑ x : B₃, c3_2 x * (L.adj x.1 u + L.adj x.1 w)) = (if u = vstar then 1 else 0) + (if w = vstar then 1 else 0) := by
    have hsingle : ∀ (u : V) (hu : u ∈ B₄),
        (∑ x : B₃, c3_2 x * (L.adj x.1 u + L.adj x.1 b₀)) =
        (if u = vstar then 1 else 0) + (if b₀ = vstar then 1 else 0) := fun u hu => by
      by_cases hu0 : u = b₀
      · subst hu0
        have hzero : (∑ x : B₃, c3_2 x * (L.adj x.1 b₀ + L.adj x.1 b₀)) = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [char2_add_self, mul_zero]
        rw [hzero, char2_add_self]
      · let ku : Fin (s + 1) := eB4_rest.symm ⟨u, Finset.mem_erase.mpr ⟨hu0, hu⟩⟩
        have hku_val : (eB4_rest ku).1 = u := by simp [ku]
        have hku_eq : ku.succ = eB₄.symm ⟨u, hu⟩ := by
          apply eB₄.injective; apply Subtype.ext
          have := hku_val; simpa [eB4_rest] using this
        dsimp only [c3_2, cvec, vstar]
        cases i_star using Fin.cases with
        | zero =>
          have hv0 : (eB₄ 0).1 = b₀ := rfl
          have h1 : (∑ x : B₃, (∑ j : Fin (s + 1), M4⁻¹ j.succ (eB₃.symm x)) * (L.adj x.1 u + L.adj x.1 b₀)) = 1 := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, ← hku_val]
            simp_rw [hM4_row_col]; simp
          simpa [hv0, hu0] using h1
        | succ j =>
          have hv_ne0 : b₀ ≠ (eB₄ j.succ).1 := fun h => Fin.succ_ne_zero j (eB₄.injective (Subtype.ext h)).symm
          have huv : (j = ku) ↔ (u = (eB₄ j.succ).1) := by
            constructor
            · rintro rfl; exact hku_val.symm
            · intro h; apply Fin.succ_injective; rw [hku_eq]; apply eB₄.injective; apply Subtype.ext; simpa using h.symm
          have h1 := hM4_row_col j ku
          rw [hku_val] at h1
          simp only [Fin.cases_succ, h1, if_neg hv_ne0, add_zero, huv]
    intro u w hu hw
    have hsplit : (∑ x : B₃, c3_2 x * (L.adj x.1 u + L.adj x.1 w)) =
        (∑ x : B₃, c3_2 x * (L.adj x.1 u + L.adj x.1 b₀)) +
        (∑ x : B₃, c3_2 x * (L.adj x.1 w + L.adj x.1 b₀)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 : L.adj x.1 b₀ + L.adj x.1 b₀ = 0 := char2_add_self _
      calc c3_2 x * (L.adj x.1 u + L.adj x.1 w)
          = c3_2 x * (L.adj x.1 u + L.adj x.1 w + (L.adj x.1 b₀ + L.adj x.1 b₀)) := by rw [h2, add_zero]
        _ = _ := by ring
    rw [hsplit, hsingle u hu, hsingle w hw]
    have h2 : (if b₀ = vstar then (1 : ZMod 2) else 0) + (if b₀ = vstar then 1 else 0) = 0 := char2_add_self _
    have hrew : ((if u = vstar then (1 : ZMod 2) else 0) + (if b₀ = vstar then 1 else 0)) +
        ((if w = vstar then 1 else 0) + (if b₀ = vstar then 1 else 0)) =
        ((if u = vstar then 1 else 0) + (if w = vstar then 1 else 0)) +
        ((if b₀ = vstar then 1 else 0) + (if b₀ = vstar then 1 else 0)) := by ring
    rw [hrew, h2, add_zero]
  have hr₂_B4 : r₂ ∈ B₄ := (Finset.mem_erase.mp hr₂).2
  have hr₂_ne : r₂ ≠ vstar := (Finset.mem_erase.mp hr₂).1
  have hc2_orth : ∀ j : Fin s, (∑ x : B₃, c3_2 x * (L.adj x.1 (eD₂ j).1 + L.adj x.1 r₂)) = 0 := fun j => by
    have hj_er : (eD₂ j).1 ∈ B₄.erase vstar := (Finset.mem_erase.mp (eD₂ j).2).2
    rw [hc2_diff (eD₂ j).1 r₂ (Finset.mem_erase.mp hj_er).2 hr₂_B4,
        if_neg (Finset.mem_erase.mp hj_er).1, if_neg hr₂_ne, add_zero]
  have hc2_eps2 : (∑ x : B₃, c3_2 x * (L.adj x.1 vstar + L.adj x.1 r₂)) = 1 := by
    rw [hc2_diff vstar r₂ hvstar hr₂_B4, if_pos rfl, if_neg hr₂_ne, add_zero]
  have hc2_ne : c3_2 ≠ 0 := fun h => by simp [h] at hc2_eps2
  -- Build invertible `(s + 2) × (s + 2)` matrix `M₂_full = [1 | T_{D₂}^{(2)} | T_{vstar}^{(2)}]` on `B₃` to read off minors = `c3_2`!
  let eB4_r2 : Fin (s + 1) ≃ (B₄.erase r₂ : Finset V) :=
    { toFun := Fin.lastCases ⟨vstar, Finset.mem_erase.mpr ⟨hr₂_ne.symm, hvstar⟩⟩
        (fun j => ⟨(eD₂ j).1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (eD₂ j).2).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ j).2).2).2⟩⟩)
      invFun := fun v =>
        if hv : v.1 = vstar then Fin.last s
        else (eD₂.symm ⟨v.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp v.2).1,
          Finset.mem_erase.mpr ⟨hv, (Finset.mem_erase.mp v.2).2⟩⟩⟩).castSucc
      left_inv := fun k => Fin.lastCases (by simp) (fun j => by
        have hne : (eD₂ j).1 ≠ vstar := (Finset.mem_erase.mp (Finset.mem_erase.mp (eD₂ j).2).2).1
        simp [hne]) k
      right_inv := fun v => by
        by_cases hv : v.1 = vstar
        · simp [hv]; exact Subtype.ext hv.symm
        · simp [hv] }
  have hInd_M2 : AffColIndep (fun (k : Fin (s + 1)) (x : B₃) =>
      Fin.lastCases (L.adj x.1 vstar + L.adj x.1 r₂) (fun j => L.adj x.1 (eD₂ j).1 + L.adj x.1 r₂) k) := by
    have h0 := affColIndep_of_gInd_eq_one L B₃ B₄ h34 hB3_card hB4_card hg34 r₂ hr₂_B4 eB4_r2
    have hEq : (fun (k : Fin (s + 1)) (x : B₃) => L.adj x.1 (eB4_r2 k).1 + L.adj x.1 r₂) =
        (fun (k : Fin (s + 1)) (x : B₃) => Fin.lastCases (L.adj x.1 vstar + L.adj x.1 r₂)
          (fun j => L.adj x.1 (eD₂ j).1 + L.adj x.1 r₂) k) := by
      funext k x; refine Fin.lastCases (by simp [eB4_r2]) (fun j => by simp [eB4_r2]) k
    rwa [hEq] at h0
  let M₂_full : Matrix (Fin (s + 2)) (Fin (s + 2)) (ZMod 2) :=
    augF2Mat eB₃ (fun k x => Fin.lastCases (L.adj x.1 vstar + L.adj x.1 r₂) (fun j => L.adj x.1 (eD₂ j).1 + L.adj x.1 r₂) k)
  have hM2_det : M₂_full.det = 1 := augF2Mat_det_eq_one_of_affColIndep eB₃ _ hInd_M2
  have hM2_unit : IsUnit M₂_full.det := by rw [hM2_det]; exact isUnit_one
  have hc2_eq_row : ∀ i : Fin (s + 2), c3_2 (eB₃ i) = M₂_full⁻¹ (Fin.last (s + 1)) i := by
    have hvec : (fun i => c3_2 (eB₃ i)) ᵥ* M₂_full = Pi.single (Fin.last (s + 1)) 1 := by
      funext col
      refine Fin.cases ?_ (fun k => ?_) col
      · simp only [Matrix.vecMul, dotProduct, M₂_full, augF2Mat, Matrix.of_apply, Fin.cases_zero, mul_one,
          Pi.single_apply, if_neg (by intro h; have := congrArg Fin.val h; simp at this : (0 : Fin (s + 2)) ≠ Fin.last (s + 1))]
        rw [Equiv.sum_comp eB₃]; exact hc2_sum
      · refine Fin.lastCases ?_ (fun j => ?_) k
        · have hlast : (Fin.last s : Fin (s + 1)).succ = Fin.last (s + 1) := rfl
          simp only [Matrix.vecMul, dotProduct, M₂_full, augF2Mat, Matrix.of_apply, Fin.cases_succ,
            Fin.lastCases_last, Pi.single_apply]
          rw [if_pos hlast]
          exact (Equiv.sum_comp eB₃ (fun x => c3_2 x * (L.adj x.1 vstar + L.adj x.1 r₂))).trans hc2_eps2
        · have hne : j.castSucc.succ ≠ Fin.last (s + 1) := by intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [Matrix.vecMul, dotProduct, M₂_full, augF2Mat, Matrix.of_apply, Fin.cases_succ,
            Fin.lastCases_castSucc, Pi.single_eq_of_ne hne]
          exact (Equiv.sum_comp eB₃ (fun x => c3_2 x * (L.adj x.1 (eD₂ j).1 + L.adj x.1 r₂))).trans (hc2_orth j)
    have hmul := congrArg (· ᵥ* M₂_full⁻¹) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M₂_full hM2_unit, Matrix.vecMul_one] at hmul
    intro i; have hi := congrFun hmul i
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hi
  have hc2_minor : ∀ (x : B₃) (eB3x : Fin (s + 1) ≃ (B₃.erase x.1 : Finset V)),
      (augF2Mat eB3x (fun j y => L.adj y.1 (eD₂ j).1 + L.adj y.1 r₂)).det = c3_2 x := by
    intro x eB3x
    let ix := eB₃.symm x
    have hinv_adj : M₂_full⁻¹ = M₂_full.adjugate := by rw [Matrix.inv_def, hM2_det, Ring.inverse_one, one_smul]
    have hc_eq : c3_2 x = (M₂_full.submatrix (Fin.succAbove ix) Fin.castSucc).det := by
      have h1 := hc2_eq_row ix; simp only [ix, Equiv.apply_symm_apply] at h1
      rw [h1, hinv_adj, Matrix.adjugate_apply, Matrix.det_succ_row (M₂_full.updateRow ix (Pi.single (Fin.last (s + 1)) 1)) ix]
      rw [Finset.sum_eq_single (Fin.last (s + 1))]
      · have hsign : (-1 : ZMod 2) ^ (ix.1 + (Fin.last (s + 1) : Fin (s + 2)).1) = 1 := by simp [char2_neg_eq (1 : ZMod 2)]
        rw [hsign, one_mul, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
        congr 1; ext r c
        simp [Matrix.submatrix_apply, Fin.succAbove_last]
      · intro j _ hj; rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hc_eq]
    let ePerm : Fin (s + 1) ≃ Fin (s + 1) :=
      { toFun := fun i => eB3x.symm ⟨(eB₃ (ix.succAbove i)).1,
          Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne ix i (by
            have h' : eB₃ (ix.succAbove i) = x := Subtype.ext h
            have := congrArg eB₃.symm h'; simpa [ix] using this), (eB₃ _).2⟩⟩
        invFun := fun i =>
          have hne : eB₃.symm ⟨(eB3x i).1, (Finset.mem_erase.mp (eB3x i).2).2⟩ ≠ ix := fun h =>
            (Finset.mem_erase.mp (eB3x i).2).1 (by
              have := congrArg (fun k => (eB₃ k).1) h; simpa [ix] using this)
          (Fin.exists_succAbove_eq hne).choose
        left_inv := fun i => by
          dsimp only
          apply Fin.succAbove_right_injective (p := ix)
          rw [show ∀ (a : Fin (s + 2)) (ha : a ≠ ix), ix.succAbove (Fin.exists_succAbove_eq ha).choose = a from
            fun _ ha => (Fin.exists_succAbove_eq ha).choose_spec]
          · simp
          · simpa using Fin.succAbove_ne ix i
        right_inv := fun i => by
          dsimp only
          have hne : eB₃.symm ⟨(eB3x i).1, (Finset.mem_erase.mp (eB3x i).2).2⟩ ≠ ix := fun h =>
            (Finset.mem_erase.mp (eB3x i).2).1 (by
              have := congrArg (fun k => (eB₃ k).1) h; simpa [ix] using this)
          have hspec := (Fin.exists_succAbove_eq hne).choose_spec
          apply eB3x.injective; apply Subtype.ext
          have := congrArg (fun k => (eB₃ k).1) hspec; simpa using this }
    rw [← det_submatrix_equiv_char2 ePerm (Equiv.refl _)]
    congr 1; ext i j
    refine Fin.cases (by simp [augF2Mat, M₂_full]) (fun c => ?_) j
    simp [augF2Mat, M₂_full, ePerm, Fin.castSucc_succ]
  -- Assemble all conclusions!
  have hInd_B1_S1 : AffColIndep (fun j (x : B₁') => L.adj x.1 (eD₁ j).1 + L.adj x.1 r₁) :=
    affColIndep_of_gInd_eq_one L B₁' B₂' h12 hB1_card hB2_card hg12 r₁ hr₁ eD₁
  have hInd_B1_S2 : AffColIndep (fun j (x : B₁') => L.adj x.1 (eD₂ j).1 + L.adj x.1 r₂) :=
    affColIndep_of_gInd_eq_one L B₁' (B₄.erase vstar)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) h14)
      hB1_card hS2_card (by rw [hg_erase i_star, hi_good]) r₂ hr₂ eD₂
  exact ⟨vstar, hvstar, r₁, hr₁, eD₁, r₂, hr₂, eD₂, c3_1, c3_2,
    hInd_B1_S1, hInd_B1_S2, hc1_ne, hc2_ne, hc_diff.symm,
    hc1_sum, hc1_orth, hc2_sum, hc2_orth, hc1_minor, hc2_minor, hc2_eps2⟩

end Lemma12

/-! ### Section 3: Lemma 2.1 — Shifted Schur-Vandermonde Determinant Identity -/

section Lemma21

/-- **Generalized Vandermonde determinant `(0, 1, ..., n - 1, n + 1)`:**
For any `n ≥ 0` and any vector `w : Fin (n + 1) → K` over a commutative ring `K`,
`det (w_j^{0, 1, ..., n - 1, n + 1}) = (∑ j, w_j) * det (vandermonde w)`. -/
lemma det_genVandermonde_skip_top {n : ℕ} {K : Type*} [CommRing K] (w : Fin (n + 1) → K) :
    (Matrix.of fun (i j : Fin (n + 1)) => w j ^ (if i.1 < n then i.1 else n + 1)).det =
    (∑ j : Fin (n + 1), w j) * (Matrix.vandermonde w).det := by
  nontriviality K
  -- Monic polynomial `P(X) = ∏ j, (X - w j)` of degree `n + 1` vanishes at every `w j`:
  let P : Polynomial K := ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (w j))
  have hP_eval : ∀ j : Fin (n + 1), P.eval (w j) = 0 := fun j => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hP_props : ∀ (S : Finset (Fin (n + 1))),
      (∏ j ∈ S, (Polynomial.X - Polynomial.C (w j))).Monic ∧
      (∏ j ∈ S, (Polynomial.X - Polynomial.C (w j))).natDegree = S.card := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    · intro a S ha ⟨hm, hd⟩
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hm_lin : (Polynomial.X - Polynomial.C (w a)).Monic := Polynomial.monic_X_sub_C (w a)
      exact ⟨hm_lin.mul hm, by rw [hm_lin.natDegree_mul hm, Polynomial.natDegree_X_sub_C, hd]; omega⟩
  have hP_deg : P.natDegree = n + 1 := by
    exact (hP_props Finset.univ).2.trans (by simp)
  have hP_lc : P.coeff (n + 1) = 1 := by
    rw [← hP_deg]; exact (hP_props Finset.univ).1
  have hP_sub : P.coeff n = -(∑ j : Fin (n + 1), w j) := by
    have h := Polynomial.prod_X_sub_C_coeff_card_pred (s := (Finset.univ : Finset (Fin (n + 1)))) w
      (by simp)
    simpa [P] using h
  -- For each `j`, `w_j^{n+1} = (∑ w_k) * w_j^n - ∑_{r < n} P.coeff r * w_j^r`!
  have hpow_rel : ∀ j : Fin (n + 1),
      w j ^ (n + 1) = (∑ k : Fin (n + 1), w k) * w j ^ n - ∑ r : Fin n, P.coeff r.1 * w j ^ r.1 := fun j => by
    have h0 := hP_eval j
    rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt hP_deg (Nat.lt_succ_self _)),
        Finset.sum_range_succ, Finset.sum_range_succ, hP_lc, one_mul, hP_sub, neg_mul] at h0
    have hsum : (∑ x ∈ Finset.range n, P.coeff x * w j ^ x) = ∑ r : Fin n, P.coeff r.1 * w j ^ r.1 :=
      (Fin.sum_univ_eq_sum_range (fun r => P.coeff r * w j ^ r) n).symm
    rw [hsum] at h0
    linear_combination h0
  -- Left-multiply `vandermondeᵀ` (rows = powers, cols = `j`) by lower-triangular `L`!
  let M_gen : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j => w j ^ (if i.1 < n then i.1 else n + 1)
  let L_op : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i k =>
      if i.1 < n then (if i = k then 1 else 0)
      else if k.1 < n then -P.coeff k.1 else (∑ j : Fin (n + 1), w j)
  have hL_tri : L_op.BlockTriangular OrderDual.toDual := fun i k hik => by
    have hlt : i.1 < k.1 := hik
    have hi : i.1 < n := by omega
    have hne : i ≠ k := ne_of_lt hik
    simp [L_op, hi, hne]
  have hL_det : L_op.det = ∑ j : Fin (n + 1), w j := by
    rw [Matrix.det_of_isLowerTriangular L_op hL_tri, Fin.prod_univ_castSucc]
    have htop : (∏ i : Fin n, L_op i.castSucc i.castSucc) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [L_op, i.2]
    rw [htop, one_mul]; simp [L_op]
  have hmul : M_gen = L_op * (Matrix.vandermonde w)ᵀ := by
    ext i j
    simp only [M_gen, L_op, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
    by_cases hi : i.1 < n
    · rw [if_pos hi, Finset.sum_eq_single i]
      · simp [hi]
      · intro k _ hki; simp [hi, hki.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hi, Fin.sum_univ_castSucc]
      simp only [hi, ↓reduceIte, Fin.val_castSucc, Fin.is_lt, Fin.val_last, lt_irrefl, neg_mul, Finset.sum_neg_distrib]
      rw [hpow_rel j]; ring
  rw [show (Matrix.of fun i j : Fin (n + 1) => w j ^ (if i.1 < n then i.1 else n + 1)) = M_gen from rfl,
      hmul, Matrix.det_mul, hL_det, Matrix.det_transpose]

/-- Partial-fraction identity in char 2: `∑_{y ∈ U} lagWt w y * (w y)⁻¹ = (∏_{y ∈ U} w y)⁻¹`. -/
lemma lagWt_sum_inv_char2 {U K : Type*} [Fintype U] [DecidableEq U] [Nonempty U] [Field K] [CharP K 2]
    {w : U → K} (hw : Function.Injective w) (hw_ne : ∀ y : U, w y ≠ 0) :
    (∑ y : U, lagWt w y * (w y)⁻¹) = (∏ y : U, w y)⁻¹ := by
  let n := Fintype.card U
  have hn : 1 ≤ n := Fintype.card_pos
  let eU : Fin n ≃ U := (Fintype.equivFin U).symm
  let x : Fin n → K := w ∘ eU
  have hx : Function.Injective x := hw.comp eU.injective
  let P : Polynomial K := ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))
  have hP_eval : ∀ i : Fin n, P.eval (x i) = 0 := fun i => by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hP_deg : P.natDegree = n := by
    have h : ∀ (S : Finset (Fin n)), (∏ i ∈ S, (Polynomial.X - Polynomial.C (x i))).Monic ∧
        (∏ i ∈ S, (Polynomial.X - Polynomial.C (x i))).natDegree = S.card := fun S => by
      refine Finset.induction_on S (by simp) fun a S ha ⟨hm, hd⟩ => ?_
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hlin := Polynomial.monic_X_sub_C (x a)
      exact ⟨hlin.mul hm, by rw [hlin.natDegree_mul hm, Polynomial.natDegree_X_sub_C, hd]; omega⟩
    exact (h Finset.univ).2.trans (by simp)
  have hP_lc : P.coeff n = 1 := by
    rw [← hP_deg]; exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (x i))
  have hP_0 : P.coeff 0 = ∏ i : Fin n, x i := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun i _ => by simp [char2_neg_eq]
  have hP_inv : ∀ i : Fin n, P.coeff 0 * (x i)⁻¹ = ∑ r ∈ Finset.range n, P.coeff (r + 1) * x i ^ r := fun i => by
    have h0 := hP_eval i
    rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt hP_deg (Nat.lt_succ_self _)),
        Finset.sum_range_succ'] at h0
    simp only [pow_zero, mul_one] at h0
    have hmul : x i * (∑ r ∈ Finset.range n, P.coeff (r + 1) * x i ^ r) = P.coeff 0 := by
      have h1 : x i * (∑ r ∈ Finset.range n, P.coeff (r + 1) * x i ^ r) =
          ∑ r ∈ Finset.range n, P.coeff (r + 1) * x i ^ (r + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [pow_succ]; ring
      rw [h1]
      have h2 : (∑ r ∈ Finset.range n, P.coeff (r + 1) * x i ^ (r + 1)) + P.coeff 0 = 0 := h0
      calc (∑ r ∈ Finset.range n, P.coeff (r + 1) * x i ^ (r + 1))
          = ((∑ r ∈ Finset.range n, P.coeff (r + 1) * x i ^ (r + 1)) + P.coeff 0) + P.coeff 0 := by
              rw [add_assoc, char2_add_self, add_zero]
        _ = P.coeff 0 := by rw [h2, zero_add]
    have hx_ne : x i ≠ 0 := hw_ne (eU i)
    calc P.coeff 0 * (x i)⁻¹
        = (x i * ∑ r ∈ Finset.range n, P.coeff (r + 1) * x i ^ r) * (x i)⁻¹ := by rw [hmul]
      _ = (x i * (x i)⁻¹) * ∑ r ∈ Finset.range n, P.coeff (r + 1) * x i ^ r := by ring
      _ = _ := by rw [mul_inv_cancel₀ hx_ne, one_mul]
  have hprod_eq : (∏ y : U, w y) = P.coeff 0 := by rw [hP_0]; exact (Equiv.prod_comp eU w).symm
  have hsum_eq : P.coeff 0 * (∑ y : U, lagWt w y * (w y)⁻¹) = 1 := by
    rw [← Equiv.sum_comp eU (fun y => lagWt w y * (w y)⁻¹), Finset.mul_sum]
    have hrew : (∑ i : Fin n, P.coeff 0 * (lagWt w (eU i) * (w (eU i))⁻¹)) =
        ∑ i : Fin n, ∑ r ∈ Finset.range n, P.coeff (r + 1) * (Harborth.Paper1.lagrangeWeight x i * x i ^ r) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← lagWt_reindex eU w i, show w ∘ eU = x from rfl, lagWt_eq_lagrangeWeight, show w (eU i) = x i from rfl]
      have hinv := hP_inv i
      calc P.coeff 0 * (Harborth.Paper1.lagrangeWeight x i * (x i)⁻¹)
          = Harborth.Paper1.lagrangeWeight x i * (P.coeff 0 * (x i)⁻¹) := by ring
        _ = Harborth.Paper1.lagrangeWeight x i * ∑ r ∈ Finset.range n, P.coeff (r + 1) * x i ^ r := by rw [hinv]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    have h1 : (∑ i : Fin n, P.coeff 0 * (lagWt w (eU i) * (w (eU i))⁻¹)) =
        ∑ r ∈ Finset.range n, P.coeff (r + 1) * (∑ i : Fin n, Harborth.Paper1.lagrangeWeight x i * x i ^ r) := by
      rw [hrew, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have hn1 : n = (n - 1) + 1 := by omega
    have hrange : (∑ r ∈ Finset.range n, P.coeff (r + 1) * ∑ i : Fin n, Harborth.Paper1.lagrangeWeight x i * x i ^ r) =
        (∑ r ∈ Finset.range (n - 1), P.coeff (r + 1) * ∑ i : Fin n, Harborth.Paper1.lagrangeWeight x i * x i ^ r) +
        P.coeff n * ∑ i : Fin n, Harborth.Paper1.lagrangeWeight x i * x i ^ (n - 1) := by
      rw [show Finset.range n = Finset.range ((n - 1) + 1) by rw [← hn1], Finset.sum_range_succ, ← hn1]
    rw [hrange]
    have hlt0 : (∑ r ∈ Finset.range (n - 1), P.coeff (r + 1) * ∑ i : Fin n, Harborth.Paper1.lagrangeWeight x i * x i ^ r) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        rw [lagrange_sum_pow_zero (by omega) hx (by have := Finset.mem_range.mp hr; omega), mul_zero]
    rw [hlt0, zero_add, hP_lc, one_mul]
    exact lagrange_sum_pow_top hn hx
  rw [hprod_eq]
  exact eq_inv_of_mul_eq_one_right hsum_eq

/-- The `s × s` shifted bottom-right matrix `M_BR(U; S, x_*)` of Lemma 2.1 (`PROOF_CONJD_4S6_ALL.md` §2). -/
noncomputable def shiftedBRMat {U K : Type*} [Fintype U] [DecidableEq U] [Field K]
    (w : U → K) (s : ℕ) (v : Fin s → U → ZMod 2) (x_bit : Fin s → ZMod 2) :
    Matrix (Fin s) (Fin s) K :=
  Matrix.of fun k a =>
    if k.1 = 0 then
      (∏ y : U, w y)⁻¹ * tourEntry (K := K) (x_bit a) +
      ∑ y : U, tourEntry (K := K) (v a y) * lagWt w y * (w y)⁻¹
    else
      ∑ y : U, tourEntry (K := K) (v a y) * lagWt w y * w y ^ (k.1 - 1)

/-- **Lemma 2.1 (Shifted Schur-Vandermonde Determinant Identity over any char-2 field `K`):**
If `|U| = s + 1`, `U` is an `(s + 1)`-base of `v : Fin s → U → ZMod 2` (`AffColIndep v`), and
`α : U → ZMod 2` satisfies `∑ α = 1` and `x_bit a = ∑ y, α y * v a y` for all `a : Fin s`, then:
`det (shiftedBRMat w s v x_bit) = (∏ y, w y)⁻¹ * (det vandermonde (w ∘ eU))⁻¹ * ∑ y, tourEntry (α y) * w y`! -/
theorem det_shifted_schur_vandermonde {U K : Type*} [Fintype U] [DecidableEq U] [Field K] [CharP K 2]
    {s : ℕ} (hs : 1 ≤ s) (eU : Fin (s + 1) ≃ U)
    {w : U → K} (hw : Function.Injective w) (hw_ne : ∀ y : U, w y ≠ 0)
    (v : Fin s → U → ZMod 2) (hInd : AffColIndep v)
    (x_bit : Fin s → ZMod 2) (α : U → ZMod 2)
    (hα_sum : (∑ y : U, α y) = 1)
    (hα_rel : ∀ a : Fin s, x_bit a = ∑ y : U, α y * v a y) :
    (shiftedBRMat w s v x_bit).det =
      (∏ y : U, w y)⁻¹ * (Matrix.vandermonde (w ∘ eU)).det⁻¹ * (∑ y : U, tourEntry (K := K) (α y) * w y) := by
  let prodU : K := ∏ y : U, w y
  have hprodU_ne : prodU ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => hw_ne y
  let w' : Fin (s + 1) → K := fun j => w (eU j)
  have hw'_inj : Function.Injective w' := hw.comp eU.injective
  have hV_ne : (Matrix.vandermonde w').det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (hw'_inj h).symm)
  -- Build the `(s + 1) × (s + 1)` augmented matrix `W_α * B_K`!
  let W_α : Matrix (Fin (s + 1)) (Fin (s + 1)) K :=
    Matrix.of fun r j =>
      if r.1 = 0 then lagWt w (eU j) * (w' j)⁻¹ + prodU⁻¹ * tourEntry (K := K) (α (eU j))
      else if r.1 < s then lagWt w (eU j) * w' j ^ (r.1 - 1)
      else lagWt w (eU j) * w' j ^ s
  let B_K : Matrix (Fin (s + 1)) (Fin (s + 1)) K := (augF2Mat eU v).map (ZMod.castHom (dvd_refl 2) K)
  have hcast : ∀ b : ZMod 2, ZMod.castHom (dvd_refl 2) K b = tourEntry (K := K) b := fun b => by
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 b with rfl | rfl <;> simp [tourEntry]
  have hB_det : B_K.det = 1 := by
    have h1 := augF2Mat_det_eq_one_of_affColIndep eU v hInd
    have hmap : B_K.det = ZMod.castHom (dvd_refl 2) K (augF2Mat eU v).det := by
      rw [RingHom.map_det]; rfl
    rw [hmap, h1, map_one]
  -- Check `W_α * B_K` has col `0` equal to `Pi.single (Fin.last s) 1` and top-right `s × s` equal to `shiftedBRMat`!
  have hcol0 : ∀ r : Fin (s + 1), (W_α * B_K) r 0 = if r = Fin.last s then 1 else 0 := fun r => by
    simp only [Matrix.mul_apply, W_α, B_K, Matrix.map_apply, hcast, augF2Mat, Matrix.of_apply,
      Fin.cases_zero, tourEntry_one, mul_one]
    by_cases hr0 : r.1 = 0
    · have hr_ne : r ≠ Fin.last s := fun h => by subst h; simp at hr0; omega
      rw [if_neg hr_ne]
      simp only [hr0, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : (∑ j : Fin (s + 1), lagWt w (eU j) * (w' j)⁻¹) = prodU⁻¹ := by
        rw [show (∑ j : Fin (s + 1), lagWt w (eU j) * (w' j)⁻¹) = ∑ y : U, lagWt w y * (w y)⁻¹ from
          Equiv.sum_comp eU (fun y => lagWt w y * (w y)⁻¹)]
        have : Nonempty U := ⟨eU 0⟩
        exact lagWt_sum_inv_char2 hw hw_ne
      have h2 : (∑ j : Fin (s + 1), tourEntry (K := K) (α (eU j))) = 1 := by
        rw [Equiv.sum_comp eU (fun y => tourEntry (K := K) (α y)), ← tourEntry_sum, hα_sum, tourEntry_one]
      rw [h1, h2, mul_one, char2_add_self]
    · by_cases hrs : r.1 < s
      · have hr_ne : r ≠ Fin.last s := fun h => by subst h; simp at hrs
        rw [if_neg hr_ne]; simp only [hr0, hrs, ↓reduceIte]
        have hsum : (∑ j : Fin (s + 1), lagWt w (eU j) * w' j ^ (r.1 - 1)) =
            ∑ j : Fin (s + 1), Harborth.Paper1.lagrangeWeight w' j * w' j ^ (r.1 - 1) :=
          Finset.sum_congr rfl fun j _ => by rw [← lagWt_reindex eU w j, show w ∘ eU = w' from rfl, lagWt_eq_lagrangeWeight]
        rw [hsum]
        exact lagrange_sum_pow_zero (by omega) hw'_inj (by omega)
      · have hr_eq : r = Fin.last s := Fin.ext (by have := r.2; simp only [Fin.val_last]; omega)
        rw [if_pos hr_eq]; simp only [hr0, hrs, ↓reduceIte]
        have hsum : (∑ j : Fin (s + 1), lagWt w (eU j) * w' j ^ s) =
            ∑ j : Fin (s + 1), Harborth.Paper1.lagrangeWeight w' j * w' j ^ ((s + 1) - 1) :=
          Finset.sum_congr rfl fun j _ => by rw [← lagWt_reindex eU w j, show w ∘ eU = w' from rfl, lagWt_eq_lagrangeWeight]; simp
        rw [hsum]
        exact lagrange_sum_pow_top (by omega) hw'_inj
  have htop_right : (W_α * B_K).submatrix Fin.castSucc Fin.succ = shiftedBRMat w s v x_bit := by
    ext k a
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, W_α, B_K, Matrix.map_apply, hcast, augF2Mat,
      Matrix.of_apply, Fin.cases_succ, shiftedBRMat, Fin.val_castSucc, k.2, ↓reduceIte]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · have hx : tourEntry (K := K) (x_bit a) = ∑ j : Fin (s + 1), tourEntry (K := K) (α (eU j)) * tourEntry (K := K) (v a (eU j)) := by
          rw [hα_rel a, tourEntry_sum, ← Equiv.sum_comp eU]
          exact Finset.sum_congr rfl fun j _ => tourEntry_mul _ _
        rw [hx, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      · rw [← Equiv.sum_comp eU (fun y => tourEntry (K := K) (v a y) * lagWt w y * (w y)⁻¹)]
        exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [hk0, ↓reduceIte]
      rw [← Equiv.sum_comp eU (fun y => tourEntry (K := K) (v a y) * lagWt w y * w y ^ (k.1 - 1))]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hdet_eq : (shiftedBRMat w s v x_bit).det = W_α.det := by
    rw [← htop_right, ← det_first_col_last_one_char2 _ hcol0, Matrix.det_mul, hB_det, mul_one]
  rw [hdet_eq]
  -- Split `W_α.det = Δ₁ + Δ₂` by row-0 multilinearity (`Matrix.det_updateRow_add`)!
  let row1 : Fin (s + 1) → K := fun j => lagWt w (eU j) * (w' j)⁻¹
  let row2 : Fin (s + 1) → K := fun j => prodU⁻¹ * tourEntry (K := K) (α (eU j))
  have hW_upd : W_α = W_α.updateRow 0 (row1 + row2) := by
    ext r j
    by_cases hr : r = 0
    · subst hr; simp [Matrix.updateRow_self, W_α, row1, row2]
    · simp [Matrix.updateRow_ne hr]
  rw [hW_upd, Matrix.det_updateRow_add]
  -- Evaluate `Δ₁ = (W_α.updateRow 0 row1).det = prodU⁻¹ * V⁻¹ * ∑ w'`:
  have hΔ₁ : (W_α.updateRow 0 row1).det = prodU⁻¹ * (Matrix.vandermonde w').det⁻¹ * (∑ j : Fin (s + 1), w' j) := by
    let M_gv : Matrix (Fin (s + 1)) (Fin (s + 1)) K :=
      Matrix.of fun r j => w' j ^ (if r.1 < s then r.1 else s + 1)
    let D_col : Matrix (Fin (s + 1)) (Fin (s + 1)) K := Matrix.diagonal (fun j => lagWt w (eU j) * (w' j)⁻¹)
    have hfac : W_α.updateRow 0 row1 = M_gv * D_col := by
      ext r j
      simp only [Matrix.mul_diagonal, M_gv, Matrix.of_apply, D_col]
      by_cases hr0 : r = 0
      · subst hr0; simp [Matrix.updateRow_self, row1, show 0 < s by omega]
      · have hr0' : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
        rw [Matrix.updateRow_ne hr0]
        by_cases hrs : r.1 < s
        · simp only [W_α, Matrix.of_apply, hr0', hrs, ↓reduceIte]
          have hp : w' j ^ r.1 * (w' j)⁻¹ = w' j ^ (r.1 - 1) := by
            have h1 : w' j ^ r.1 = w' j ^ (r.1 - 1) * w' j := by rw [← pow_succ]; congr 1; omega
            rw [h1, mul_assoc, mul_inv_cancel₀ (hw_ne (eU j)), mul_one]
          calc lagWt w (eU j) * w' j ^ (r.1 - 1)
              = (w' j ^ r.1 * (w' j)⁻¹) * lagWt w (eU j) := by rw [hp]; ring
            _ = _ := by ring
        · simp only [W_α, Matrix.of_apply, hr0', hrs, ↓reduceIte]
          have hp : w' j ^ (s + 1) * (w' j)⁻¹ = w' j ^ s := by
            rw [pow_succ, mul_assoc, mul_inv_cancel₀ (hw_ne (eU j)), mul_one]
          calc lagWt w (eU j) * w' j ^ s
              = (w' j ^ (s + 1) * (w' j)⁻¹) * lagWt w (eU j) := by rw [hp]; ring
            _ = _ := by ring
    have hD_det : D_col.det = (Matrix.vandermonde w').det⁻¹ ^ 2 * prodU⁻¹ := by
      rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have h1 : (∏ j : Fin (s + 1), lagWt w (eU j)) = ((Matrix.vandermonde w').det ^ 2)⁻¹ := by
        have hrew : (∏ j : Fin (s + 1), lagWt w (eU j)) = ∏ j : Fin (s + 1), lagWt w' j :=
          Finset.prod_congr rfl fun j _ => (lagWt_reindex eU w j).symm
        rw [hrew]; exact prod_lagWt_eq_inv_vandermonde_sq_char2 w'
      have h2 : (∏ j : Fin (s + 1), w' j) = prodU := Equiv.prod_comp eU w
      rw [h1, h2, inv_pow]
    rw [hfac, Matrix.det_mul, det_genVandermonde_skip_top w', hD_det]
    field_simp [hV_ne, hprodU_ne]
  -- Evaluate `Δ₂ = (W_α.updateRow 0 row2).det = prodU⁻¹ * V⁻¹ * (∑ w' + ∑ α_j w'_j)`:
  have hΔ₂ : (W_α.updateRow 0 row2).det =
      prodU⁻¹ * (Matrix.vandermonde w').det⁻¹ * ((∑ j : Fin (s + 1), w' j) + ∑ j : Fin (s + 1), tourEntry (K := K) (α (eU j)) * w' j) := by
    rw [Matrix.det_succ_row_zero (W_α.updateRow 0 row2)]
    have hterm : ∀ j0 : Fin (s + 1),
        (-1 : K) ^ j0.1 * (W_α.updateRow 0 row2) 0 j0 *
          ((W_α.updateRow 0 row2).submatrix Fin.succ j0.succAbove).det =
        prodU⁻¹ * (Matrix.vandermonde w').det⁻¹ * (tourEntry (K := K) (α (eU j0)) * ((∑ k : Fin (s + 1), w' k) + w' j0)) := by
      intro j0
      have hsign : (-1 : K) ^ j0.1 = 1 := by simp [char2_neg_eq (1 : K)]
      rw [hsign, one_mul, Matrix.updateRow_self]
      -- Submatrix on `s` vertices `w_sub := w' ∘ j0.succAbove`:
      let w_sub : Fin s → K := fun c => w' (j0.succAbove c)
      let M_sub_gv : Matrix (Fin s) (Fin s) K :=
        Matrix.of fun r c => w_sub c ^ (if r.1 < s - 1 then r.1 else s)
      let D_sub : Matrix (Fin s) (Fin s) K := Matrix.diagonal (fun c => lagWt w (eU (j0.succAbove c)))
      have hsub_eq : (W_α.updateRow 0 row2).submatrix Fin.succ j0.succAbove = M_sub_gv * D_sub := by
        ext r c
        simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero r), W_α, Matrix.of_apply,
          Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Matrix.mul_diagonal, M_sub_gv, D_sub, w_sub]
        by_cases hr : r.1 < s - 1
        · have hr' : r.1 + 1 < s := by omega
          simp only [hr, hr', ↓reduceIte, Nat.add_sub_cancel]; ring
        · have hr' : ¬ (r.1 + 1 < s) := by omega
          simp only [hr, hr', ↓reduceIte]; ring
      -- `det M_sub_gv = (∑ c, w_sub c) * (vandermonde w_sub).det`:
      have hgv_sub : M_sub_gv.det = (∑ c : Fin s, w_sub c) * (Matrix.vandermonde w_sub).det := by
        let eS : Fin (s - 1 + 1) ≃ Fin s := finCongr (by omega)
        have h1 : M_sub_gv = (Matrix.of fun i j : Fin (s - 1 + 1) =>
            (w_sub ∘ eS) j ^ (if i.1 < s - 1 then i.1 else (s - 1) + 1)).reindex eS eS := by
          ext r c; simp only [M_sub_gv, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
            Function.comp_apply, Equiv.apply_symm_apply]
          have hrv : (eS.symm r).1 = r.1 := rfl
          rw [hrv]; split_ifs with h
          · rfl
          · congr 1; omega
        rw [h1, Matrix.det_reindex_self, det_genVandermonde_skip_top (w_sub ∘ eS)]
        congr 1
        · exact Equiv.sum_comp eS w_sub
        · have hv_eq : Matrix.vandermonde (w_sub ∘ eS) = (Matrix.vandermonde w_sub).reindex eS.symm eS.symm := by
            ext i j; simp [Matrix.vandermonde_apply, eS]
          rw [hv_eq, Matrix.det_reindex_self]
      -- Product of `lagWt` over `j ≠ j0` times `vandermonde w_sub`:
      have hprod_lag : D_sub.det * (Matrix.vandermonde w_sub).det = (Matrix.vandermonde w').det⁻¹ := by
        rw [Matrix.det_diagonal]
        have hfull : (∏ j : Fin (s + 1), lagWt w (eU j)) = ((Matrix.vandermonde w').det ^ 2)⁻¹ := by
          have hrew : (∏ j : Fin (s + 1), lagWt w (eU j)) = ∏ j : Fin (s + 1), lagWt w' j :=
            Finset.prod_congr rfl fun j _ => (lagWt_reindex eU w j).symm
          rw [hrew]; exact prod_lagWt_eq_inv_vandermonde_sq_char2 w'
        have hsplit_lag : lagWt w (eU j0) * (∏ c : Fin s, lagWt w (eU (j0.succAbove c))) =
            ∏ j : Fin (s + 1), lagWt w (eU j) := by
          rw [← Fin.prod_univ_succAbove (fun j => lagWt w (eU j)) j0]
        have hlag_ne : lagWt w (eU j0) ≠ 0 := by
          unfold lagWt; apply inv_ne_zero
          refine Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hy).1 (hw h).symm)
        have hv_split : (Matrix.vandermonde w').det =
            (Matrix.vandermonde w_sub).det * (∏ c : Fin s, (w' j0 + w' (j0.succAbove c))) := by
          rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
          have hprod_eq : (∏ i : Fin (s + 1), ∏ j ∈ Finset.Ioi i, (w' j - w' i)) =
              (∏ c : Fin s, ∏ d ∈ Finset.Ioi c, (w_sub d - w_sub c)) *
              ∏ c : Fin s, (w' j0 + w' (j0.succAbove c)) := by
            rw [Fin.prod_univ_succAbove (fun i : Fin (s + 1) => ∏ j ∈ Finset.Ioi i, (w' j - w' i)) j0]
            have hinner : ∀ c : Fin s, (∏ j ∈ Finset.Ioi (j0.succAbove c), (w' j - w' (j0.succAbove c))) =
                (if j0.succAbove c < j0 then (w' j0 + w' (j0.succAbove c)) else 1) *
                (∏ d ∈ Finset.Ioi c, (w_sub d - w_sub c)) := fun c => by
              by_cases hlt : j0.succAbove c < j0
              · rw [if_pos hlt]
                have hmem : j0 ∈ Finset.Ioi (j0.succAbove c) := Finset.mem_Ioi.mpr hlt
                rw [← Finset.mul_prod_erase _ _ hmem, char2_sub_eq_add]
                congr 1
                refine Finset.prod_bij (fun j hj => (Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1).choose)
                  (fun j hj => by
                    have hspec := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1).choose_spec
                    have hgt : j0.succAbove c < j := Finset.mem_Ioi.mp (Finset.mem_erase.mp hj).2
                    rw [← hspec] at hgt
                    exact Finset.mem_Ioi.mpr (Fin.succAbove_lt_succAbove_iff.mp hgt))
                  (fun j₁ h1 j₂ h2 heq => by
                    have s1 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp h1).1).choose_spec
                    have s2 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp h2).1).choose_spec
                    rw [← s1, ← s2, heq])
                  (fun d hd => ⟨j0.succAbove d, Finset.mem_erase.mpr ⟨Fin.succAbove_ne j0 d,
                    Finset.mem_Ioi.mpr (Fin.succAbove_lt_succAbove_iff.mpr (Finset.mem_Ioi.mp hd))⟩,
                    Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne j0 d)).choose_spec⟩)
                  (fun j hj => by
                    have hspec := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1).choose_spec
                    simp [w_sub, hspec])
              · rw [if_neg hlt, one_mul]
                refine Finset.prod_bij (fun j hj => (Fin.exists_succAbove_eq (by
                    have hgt : j0.succAbove c < j := Finset.mem_Ioi.mp hj
                    have hge : j0 < j0.succAbove c := lt_of_le_of_ne (not_lt.mp hlt) (Fin.succAbove_ne j0 c).symm
                    exact ne_of_gt (lt_trans hge hgt))).choose)
                  (fun j hj => by
                    have hgt : j0.succAbove c < j := Finset.mem_Ioi.mp hj
                    have hge : j0 < j0.succAbove c := lt_of_le_of_ne (not_lt.mp hlt) (Fin.succAbove_ne j0 c).symm
                    have hspec := (Fin.exists_succAbove_eq (ne_of_gt (lt_trans hge hgt))).choose_spec
                    rw [← hspec] at hgt
                    exact Finset.mem_Ioi.mpr (Fin.succAbove_lt_succAbove_iff.mp hgt))
                  (fun j₁ h1 j₂ h2 heq => by
                    have hge : j0 < j0.succAbove c := lt_of_le_of_ne (not_lt.mp hlt) (Fin.succAbove_ne j0 c).symm
                    have s1 := (Fin.exists_succAbove_eq (ne_of_gt (lt_trans hge (Finset.mem_Ioi.mp h1)))).choose_spec
                    have s2 := (Fin.exists_succAbove_eq (ne_of_gt (lt_trans hge (Finset.mem_Ioi.mp h2)))).choose_spec
                    rw [← s1, ← s2, heq])
                  (fun d hd => ⟨j0.succAbove d, Finset.mem_Ioi.mpr (Fin.succAbove_lt_succAbove_iff.mpr (Finset.mem_Ioi.mp hd)),
                    Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne j0 d)).choose_spec⟩)
                  (fun j hj => by
                    have hge : j0 < j0.succAbove c := lt_of_le_of_ne (not_lt.mp hlt) (Fin.succAbove_ne j0 c).symm
                    have hspec := (Fin.exists_succAbove_eq (ne_of_gt (lt_trans hge (Finset.mem_Ioi.mp hj)))).choose_spec
                    simp [w_sub, hspec])
            simp_rw [hinner, Finset.prod_mul_distrib]
            have hgt_prod : (∏ j ∈ Finset.Ioi j0, (w' j - w' j0)) =
                ∏ c : Fin s, if j0.succAbove c < j0 then 1 else (w' j0 + w' (j0.succAbove c)) := by
              rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
              refine Finset.prod_bij (fun j hj => (Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_Ioi.mp hj))).choose)
                (fun j hj => by
                  have hgt := Finset.mem_Ioi.mp hj
                  have hspec := (Fin.exists_succAbove_eq (ne_of_gt hgt)).choose_spec
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hspec, not_lt.mpr (le_of_lt hgt),
                    not_false_eq_true])
                (fun j₁ h1 j₂ h2 heq => by
                  have s1 := (Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_Ioi.mp h1))).choose_spec
                  have s2 := (Fin.exists_succAbove_eq (ne_of_gt (Finset.mem_Ioi.mp h2))).choose_spec
                  rw [← s1, ← s2, heq])
                (fun c hc => by
                  have hnotlt : ¬ (j0.succAbove c < j0) := (Finset.mem_filter.mp hc).2
                  have hgt : j0 < j0.succAbove c := lt_of_le_of_ne (not_lt.mp hnotlt) (Fin.succAbove_ne j0 c).symm
                  exact ⟨j0.succAbove c, Finset.mem_Ioi.mpr hgt,
                    Fin.succAbove_right_injective (Fin.exists_succAbove_eq (ne_of_gt hgt)).choose_spec⟩)
                (fun j hj => by
                  have hgt := Finset.mem_Ioi.mp hj
                  have hspec := (Fin.exists_succAbove_eq (ne_of_gt hgt)).choose_spec
                  simp only [hspec, char2_sub_eq_add, add_comm])
            have hcomb : (∏ c : Fin s, if j0.succAbove c < j0 then 1 else (w' j0 + w' (j0.succAbove c))) *
                (∏ c : Fin s, if j0.succAbove c < j0 then (w' j0 + w' (j0.succAbove c)) else 1) =
                ∏ c : Fin s, (w' j0 + w' (j0.succAbove c)) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun c _ => by split_ifs <;> ring
            rw [hgt_prod]; calc
              (∏ c : Fin s, if j0.succAbove c < j0 then 1 else w' j0 + w' (j0.succAbove c)) *
                  ((∏ c : Fin s, if j0.succAbove c < j0 then w' j0 + w' (j0.succAbove c) else 1) *
                   ∏ c : Fin s, ∏ d ∈ Finset.Ioi c, (w_sub d - w_sub c))
                = (∏ c : Fin s, ∏ d ∈ Finset.Ioi c, (w_sub d - w_sub c)) *
                    ((∏ c : Fin s, if j0.succAbove c < j0 then 1 else w' j0 + w' (j0.succAbove c)) *
                     (∏ c : Fin s, if j0.succAbove c < j0 then w' j0 + w' (j0.succAbove c) else 1)) := by ring
              _ = _ := by rw [hcomb]
          exact hprod_eq
        have hlag_inv : (lagWt w (eU j0))⁻¹ = ∏ c : Fin s, (w' j0 + w' (j0.succAbove c)) := by
          rw [← lagWt_reindex eU w j0]
          unfold lagWt; rw [inv_inv]
          refine Finset.prod_bij (fun i hi => (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1).choose)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ h1 i₂ h2 heq => by
              have s1 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp h1).1).choose_spec
              have s2 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp h2).1).choose_spec
              rw [← s1, ← s2, heq])
            (fun c _ => ⟨j0.succAbove c, Finset.mem_erase.mpr ⟨Fin.succAbove_ne j0 c, Finset.mem_univ _⟩,
              Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne j0 c)).choose_spec⟩)
            (fun i hi => by
              have hspec := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1).choose_spec
              simp only [Function.comp_apply, w', hspec, char2_sub_eq_add])
        have h1 : (∏ c : Fin s, lagWt w (eU (j0.succAbove c))) =
            ((Matrix.vandermonde w').det ^ 2)⁻¹ * (∏ c : Fin s, (w' j0 + w' (j0.succAbove c))) := by
          rw [← hlag_inv, ← hfull, ← hsplit_lag]
          field_simp [hlag_ne]
        rw [h1, hv_split]
        have hv_sub_ne : (Matrix.vandermonde w_sub).det ≠ 0 := by
          rw [hv_split] at hV_ne; exact left_ne_zero_of_mul hV_ne
        have hprod_diff_ne : (∏ c : Fin s, (w' j0 + w' (j0.succAbove c))) ≠ 0 := by
          rw [hv_split] at hV_ne; exact right_ne_zero_of_mul hV_ne
        field_simp [hv_sub_ne, hprod_diff_ne]
      have hsum_sub : (∑ c : Fin s, w_sub c) = (∑ k : Fin (s + 1), w' k) + w' j0 := by
        rw [Fin.sum_univ_succAbove w' j0]
        calc (∑ c : Fin s, w' (j0.succAbove c))
            = (w' j0 + w' j0) + ∑ c : Fin s, w' (j0.succAbove c) := by rw [char2_add_self, zero_add]
          _ = (w' j0 + ∑ c : Fin s, w' (j0.succAbove c)) + w' j0 := by ring
      rw [hsub_eq, Matrix.det_mul, hgv_sub]
      calc row2 j0 * ((∑ c : Fin s, w_sub c) * (Matrix.vandermonde w_sub).det * D_sub.det)
          = row2 j0 * (∑ c : Fin s, w_sub c) * (D_sub.det * (Matrix.vandermonde w_sub).det) := by ring
        _ = (prodU⁻¹ * tourEntry (K := K) (α (eU j0))) * ((∑ k : Fin (s + 1), w' k) + w' j0) * (Matrix.vandermonde w').det⁻¹ := by
            rw [hprod_lag, hsum_sub]
        _ = _ := by ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hα_K : (∑ j0 : Fin (s + 1), tourEntry (K := K) (α (eU j0))) = 1 := by
      rw [Equiv.sum_comp eU (fun y => tourEntry (K := K) (α y)), ← tourEntry_sum, hα_sum, tourEntry_one]
    rw [hα_K, one_mul]
  -- Add `Δ₁ + Δ₂` in char 2 (`∑ w'` cancels!):
  rw [hΔ₁, hΔ₂, ← mul_add]
  have hcancel : (∑ j : Fin (s + 1), w' j) + ((∑ j : Fin (s + 1), w' j) +
      ∑ j : Fin (s + 1), tourEntry (K := K) (α (eU j)) * w' j) =
      ∑ y : U, tourEntry (K := K) (α y) * w y := by
    rw [← add_assoc, char2_add_self, zero_add]
    exact Equiv.sum_comp eU (fun y => tourEntry (K := K) (α y) * w y)
  rw [hcancel]; rfl

end Lemma21

/-! ### Section 4: Zero-Pfaffian Block-Triangular Identity (`det_cramer_coupled_char2`) -/

section ZeroPfaffianCramer

/-- The Cramer left-kernel vector `ψ_r := det (H.submatrix (Fin.succAbove r) id)` of an
`(m + 1) × m` matrix `H`. -/
def cramerVec {m : ℕ} {K : Type*} [CommRing K] (H : Matrix (Fin (m + 1)) (Fin m) K) :
    Fin (m + 1) → K :=
  fun r => (H.submatrix (Fin.succAbove r) id).det

/-- In char 2, `cramerVec H ᵥ* H = 0` identically for every `(m + 1) × m` matrix `H`! -/
lemma cramerVec_vecMul_eq_zero {m : ℕ} {K : Type*} [CommRing K] [CharP K 2]
    (H : Matrix (Fin (m + 1)) (Fin m) K) :
    cramerVec H ᵥ* H = 0 := by
  funext c
  -- Append column `c` of `H` as column `Fin.last m` to get an `(m + 1) × (m + 1)` matrix with two equal cols!
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun r j => Fin.lastCases (H r c) (fun k => H r k) j
  have hdet0 : M.det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := c.castSucc) (j := Fin.last m) ?_ (fun r => by simp [M])
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [Matrix.det_succ_column M (Fin.last m)] at hdet0
  have hsum : (∑ r : Fin (m + 1), (-1 : K) ^ (r.1 + (Fin.last m : Fin (m + 1)).1) *
      M r (Fin.last m) * (M.submatrix (Fin.succAbove r) (Fin.succAbove (Fin.last m))).det) =
      (cramerVec H ᵥ* H) c := by
    simp only [Matrix.vecMul, dotProduct, cramerVec]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsign : (-1 : K) ^ (r.1 + (Fin.last m : Fin (m + 1)).1) = 1 := by simp [char2_neg_eq (1 : K)]
    have hsub : M.submatrix (Fin.succAbove r) (Fin.succAbove (Fin.last m)) = H.submatrix (Fin.succAbove r) id := by
      ext i j; simp [M, Fin.succAbove_last]
    rw [hsign, one_mul, hsub]; simp [M, mul_comm]
  rw [← hsum]; exact hdet0

/-- Scaling `H` by `c` scales `cramerVec` by `c ^ m`. -/
lemma cramerVec_smul {m : ℕ} {K : Type*} [CommRing K] (c : K) (H : Matrix (Fin (m + 1)) (Fin m) K) :
    cramerVec (c • H) = c ^ m • cramerVec H := by
  funext r
  simp only [cramerVec, Pi.smul_apply, smul_eq_mul]
  have hsub : (c • H).submatrix (Fin.succAbove r) id = c • (H.submatrix (Fin.succAbove r) id) := rfl
  rw [hsub, Matrix.det_smul, Fintype.card_fin]

/-- In char 2, any alternating matrix `B` (`B = Bᵀ` and `diag B = 0`) satisfies `ψ ⬝ᵥ (B *ᵥ ψ) = 0`. -/
lemma alt_quad_eq_zero_char2 {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K] [CharP K 2]
    (B : Matrix n n K) (hsym : ∀ i j, B i j = B j i) (hdiag : ∀ i, B i i = 0) (ψ : n → K) :
    ψ ⬝ᵥ (B *ᵥ ψ) = 0 := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let T : n → n → K := fun i j => ψ i * B i j * ψ j
  have hT_sym : ∀ i j, T i j = T j i := fun i j => by simp only [T, hsym i j]; ring
  have hT_diag : ∀ i, T i i = 0 := fun i => by simp [T, hdiag i]
  have hquad : ψ ⬝ᵥ (B *ᵥ ψ) = ∑ p : n × n, T p.1 p.2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type, T]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hquad]
  let S_lt : Finset (n × n) := Finset.univ.filter (fun p => (e p.1).1 < (e p.2).1)
  let S_gt : Finset (n × n) := Finset.univ.filter (fun p => (e p.2).1 < (e p.1).1)
  let S_eq : Finset (n × n) := Finset.univ.filter (fun p => p.1 = p.2)
  have hpart : (Finset.univ : Finset (n × n)) = S_lt ∪ S_gt ∪ S_eq := by
    ext ⟨i, j⟩; simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    rcases lt_trichotomy (e i).1 (e j).1 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (e.injective (Fin.ext h))
    · exact Or.inl (Or.inr h)
  have hd1 : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
  have hd2 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have heq := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hl | hg
    · have := (Finset.mem_filter.mp hl).2; rw [heq] at this; omega
    · have := (Finset.mem_filter.mp hg).2; rw [heq] at this; omega
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hEq0 : (∑ p ∈ S_eq, T p.1 p.2) = 0 :=
    Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, hT_diag]
  have hGt : (∑ p ∈ S_gt, T p.1 p.2) = ∑ p ∈ S_lt, T p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun p _ => hT_sym p.1 p.2)
  rw [hEq0, add_zero, hGt, char2_add_self]

/-- **Zero-Pfaffian Block-Triangular Identity (`det_cramer_coupled_char2`):**
For ANY char-2 field `K`, any `m : ℕ`, any alternating `(m + 1) × (m + 1)` matrices `B₁₁, B₂₂`,
any `(m + 1) × (m + 1)` matrix `B₁₂`, and any `(m + 1) × m` matrices `H₁, H₂` whose top `m × m`
minors `D₁ := cramerVec H₁ (Fin.last m)` and `D₂ := cramerVec H₂ (Fin.last m)` are BOTH nonzero:
  `det [[B₁₁, B₁₂, H₁, 0], [B₁₂ᵀ, B₂₂, 0, H₂], [H₁ᵀ, 0, 0, 0], [0, H₂ᵀ, 0, 0]] = (ψ₁ᵀ B₁₂ ψ₂)^2`! -/
theorem det_cramer_coupled_char2 {m : ℕ} {K : Type*} [Field K] [CharP K 2]
    (B₁₁ B₁₂ B₂₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hB11_sym : ∀ i j, B₁₁ i j = B₁₁ j i) (hB11_diag : ∀ i, B₁₁ i i = 0)
    (hB22_sym : ∀ i j, B₂₂ i j = B₂₂ j i) (hB22_diag : ∀ i, B₂₂ i i = 0)
    (H₁ H₂ : Matrix (Fin (m + 1)) (Fin m) K)
    (hD1 : cramerVec H₁ (Fin.last m) ≠ 0) (hD2 : cramerVec H₂ (Fin.last m) ≠ 0) :
    (Matrix.fromBlocks
      (Matrix.fromBlocks B₁₁ B₁₂ B₁₂ᵀ B₂₂)
      (Matrix.fromBlocks H₁ 0 0 H₂)
      (Matrix.fromBlocks H₁ᵀ 0 0 H₂ᵀ)
      (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)).det =
    (cramerVec H₁ ⬝ᵥ (B₁₂ *ᵥ cramerVec H₂)) ^ 2 := by
  let ψ₁ := cramerVec H₁
  let ψ₂ := cramerVec H₂
  let D₁ := ψ₁ (Fin.last m)
  let D₂ := ψ₂ (Fin.last m)
  let Φ := ψ₁ ⬝ᵥ (B₁₂ *ᵥ ψ₂)
  let P₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun i j => if i = Fin.last m then ψ₁ j else if i = j then 1 else 0
  let P₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun i j => if i = Fin.last m then ψ₂ j else if i = j then 1 else 0
  have hP1_det : P₁.det = D₁ := by
    have htri : P₁.BlockTriangular OrderDual.toDual := fun i j hij => by
      have hne : i ≠ j := ne_of_lt hij
      have hnotlast : i ≠ Fin.last m := fun h => by subst h; exact not_lt_of_ge (Fin.le_last j) hij
      simp [P₁, hne, hnotlast]
    rw [Matrix.det_of_isLowerTriangular P₁ htri, Fin.prod_univ_castSucc]
    have htop : (∏ i : Fin m, P₁ i.castSucc i.castSucc) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [P₁, Fin.castSucc_ne_last]
    rw [htop, one_mul]; simp [P₁, D₁]
  have hP2_det : P₂.det = D₂ := by
    have htri : P₂.BlockTriangular OrderDual.toDual := fun i j hij => by
      have hne : i ≠ j := ne_of_lt hij
      have hnotlast : i ≠ Fin.last m := fun h => by subst h; exact not_lt_of_ge (Fin.le_last j) hij
      simp [P₂, hne, hnotlast]
    rw [Matrix.det_of_isLowerTriangular P₂ htri, Fin.prod_univ_castSucc]
    have htop : (∏ i : Fin m, P₂ i.castSucc i.castSucc) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [P₂, Fin.castSucc_ne_last]
    rw [htop, one_mul]; simp [P₂, D₂]
  let Q : Matrix ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Fin m))
      ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Fin m)) K :=
    Matrix.fromBlocks (Matrix.fromBlocks P₁ 0 0 P₂) 0 0 1
  have hQ_det : Q.det = D₁ * D₂ := by
    simp [Q, Matrix.det_fromBlocks_zero₂₁, hP1_det, hP2_det]
  let M := Matrix.fromBlocks
      (Matrix.fromBlocks B₁₁ B₁₂ B₁₂ᵀ B₂₂)
      (Matrix.fromBlocks H₁ 0 0 H₂)
      (Matrix.fromBlocks H₁ᵀ 0 0 H₂ᵀ)
      (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)
  have hconj_det : (Q * M * Qᵀ).det = (D₁ * D₂) ^ 2 * M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQ_det]; ring
  -- Compute `Q * M * Qᵀ` as a `fromBlocks`:
  have hQMQ : Q * M * Qᵀ = Matrix.fromBlocks
      (Matrix.fromBlocks (P₁ * B₁₁ * P₁ᵀ) (P₁ * B₁₂ * P₂ᵀ) (P₂ * B₁₂ᵀ * P₁ᵀ) (P₂ * B₂₂ * P₂ᵀ))
      (Matrix.fromBlocks (P₁ * H₁) 0 0 (P₂ * H₂))
      (Matrix.fromBlocks (H₁ᵀ * P₁ᵀ) 0 0 (H₂ᵀ * P₂ᵀ))
      (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) := by
    simp only [Q, M, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  -- Check key entries of `P_j * H_j` and `P_i * B_{ij} * P_jᵀ`:
  have hPH1_last : ∀ c : Fin m, (P₁ * H₁) (Fin.last m) c = 0 := fun c => by
    have h0 := congrFun (cramerVec_vecMul_eq_zero H₁) c
    simpa [Matrix.mul_apply, P₁, Matrix.vecMul, dotProduct, ψ₁] using h0
  have hPH2_last : ∀ c : Fin m, (P₂ * H₂) (Fin.last m) c = 0 := fun c => by
    have h0 := congrFun (cramerVec_vecMul_eq_zero H₂) c
    simpa [Matrix.mul_apply, P₂, Matrix.vecMul, dotProduct, ψ₂] using h0
  have hPH1_top : ∀ (r c : Fin m), (P₁ * H₁) r.castSucc c = H₁ r.castSucc c := fun r c => by
    simp only [Matrix.mul_apply, P₁, Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceIte]
    rw [Finset.sum_eq_single r.castSucc]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPH2_top : ∀ (r c : Fin m), (P₂ * H₂) r.castSucc c = H₂ r.castSucc c := fun r c => by
    simp only [Matrix.mul_apply, P₂, Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceIte]
    rw [Finset.sum_eq_single r.castSucc]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPBP_last : ∀ (ψA ψB : Fin (m + 1) → K) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K),
      let PA : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j => if i = Fin.last m then ψA j else if i = j then 1 else 0
      let PB : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j => if i = Fin.last m then ψB j else if i = j then 1 else 0
      (PA * B * PBᵀ) (Fin.last m) (Fin.last m) = ψA ⬝ᵥ (B *ᵥ ψB) := by
    intro ψA ψB B PA PB
    simp only [Matrix.mul_apply, Matrix.transpose_apply, PA, PB, Matrix.of_apply, ↓reduceIte,
      dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hB11_0 : (P₁ * B₁₁ * P₁ᵀ) (Fin.last m) (Fin.last m) = 0 := by
    rw [hPBP_last ψ₁ ψ₁ B₁₁]; exact alt_quad_eq_zero_char2 B₁₁ hB11_sym hB11_diag ψ₁
  have hB22_0 : (P₂ * B₂₂ * P₂ᵀ) (Fin.last m) (Fin.last m) = 0 := by
    rw [hPBP_last ψ₂ ψ₂ B₂₂]; exact alt_quad_eq_zero_char2 B₂₂ hB22_sym hB22_diag ψ₂
  have hB12_Φ : (P₁ * B₁₂ * P₂ᵀ) (Fin.last m) (Fin.last m) = Φ := hPBP_last ψ₁ ψ₂ B₁₂
  have hB21_Φ : (P₂ * B₁₂ᵀ * P₁ᵀ) (Fin.last m) (Fin.last m) = Φ := by
    rw [hPBP_last ψ₂ ψ₁ B₁₂ᵀ]
    simp only [Φ, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Reindex rows to `((L₁ ⊕ L₂) ⊕ (Unit ⊕ Unit)) ⊕ (U₁_top ⊕ U₂_top)` and cols to `((U₁_top ⊕ U₂_top) ⊕ (Unit ⊕ Unit)) ⊕ (L₁ ⊕ L₂)`!
  let eRow : ((Fin m ⊕ Fin m) ⊕ (Unit ⊕ Unit)) ⊕ (Fin m ⊕ Fin m) ≃
      (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Fin m) :=
    { toFun := fun
        | Sum.inl (Sum.inl x) => Sum.inr x
        | Sum.inl (Sum.inr (Sum.inl ())) => Sum.inl (Sum.inl (Fin.last m))
        | Sum.inl (Sum.inr (Sum.inr ())) => Sum.inl (Sum.inr (Fin.last m))
        | Sum.inr (Sum.inl r) => Sum.inl (Sum.inl r.castSucc)
        | Sum.inr (Sum.inr r) => Sum.inl (Sum.inr r.castSucc)
      invFun := fun
        | Sum.inr x => Sum.inl (Sum.inl x)
        | Sum.inl (Sum.inl r) => Fin.lastCases (Sum.inl (Sum.inr (Sum.inl ()))) (fun i => Sum.inr (Sum.inl i)) r
        | Sum.inl (Sum.inr r) => Fin.lastCases (Sum.inl (Sum.inr (Sum.inr ()))) (fun i => Sum.inr (Sum.inr i)) r
      left_inv := fun
        | Sum.inl (Sum.inl _) => rfl
        | Sum.inl (Sum.inr (Sum.inl ())) => by simp
        | Sum.inl (Sum.inr (Sum.inr ())) => by simp
        | Sum.inr (Sum.inl _) => by simp
        | Sum.inr (Sum.inr _) => by simp
      right_inv := fun
        | Sum.inr _ => rfl
        | Sum.inl (Sum.inl r) => Fin.lastCases (by simp) (fun _ => by simp) r
        | Sum.inl (Sum.inr r) => Fin.lastCases (by simp) (fun _ => by simp) r }
  let eCol : ((Fin m ⊕ Fin m) ⊕ (Unit ⊕ Unit)) ⊕ (Fin m ⊕ Fin m) ≃
      (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Fin m) :=
    { toFun := fun
        | Sum.inl (Sum.inl (Sum.inl r)) => Sum.inl (Sum.inl r.castSucc)
        | Sum.inl (Sum.inl (Sum.inr r)) => Sum.inl (Sum.inr r.castSucc)
        | Sum.inl (Sum.inr (Sum.inl ())) => Sum.inl (Sum.inl (Fin.last m))
        | Sum.inl (Sum.inr (Sum.inr ())) => Sum.inl (Sum.inr (Fin.last m))
        | Sum.inr x => Sum.inr x
      invFun := fun
        | Sum.inr x => Sum.inr x
        | Sum.inl (Sum.inl r) => Fin.lastCases (Sum.inl (Sum.inr (Sum.inl ()))) (fun i => Sum.inl (Sum.inl (Sum.inl i))) r
        | Sum.inl (Sum.inr r) => Fin.lastCases (Sum.inl (Sum.inr (Sum.inr ()))) (fun i => Sum.inl (Sum.inl (Sum.inr i))) r
      left_inv := fun
        | Sum.inl (Sum.inl (Sum.inl _)) => by simp
        | Sum.inl (Sum.inl (Sum.inr _)) => by simp
        | Sum.inl (Sum.inr (Sum.inl ())) => by simp
        | Sum.inl (Sum.inr (Sum.inr ())) => by simp
        | Sum.inr _ => rfl
      right_inv := fun
        | Sum.inr _ => rfl
        | Sum.inl (Sum.inl r) => Fin.lastCases (by simp) (fun _ => by simp) r
        | Sum.inl (Sum.inr r) => Fin.lastCases (by simp) (fun _ => by simp) r }
  let H₁_top : Matrix (Fin m) (Fin m) K := H₁.submatrix Fin.castSucc id
  let H₂_top : Matrix (Fin m) (Fin m) K := H₂.submatrix Fin.castSucc id
  have hH1_top_det : H₁_top.det = D₁ := by
    simp only [D₁, ψ₁, cramerVec, H₁_top]; congr 1; ext i j; simp [Fin.succAbove_last]
  have hH2_top_det : H₂_top.det = D₂ := by
    simp only [D₂, ψ₂, cramerVec, H₂_top]; congr 1; ext i j; simp [Fin.succAbove_last]
  let Φmat : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K :=
    Matrix.fromBlocks (0 : Matrix Unit Unit K) (Matrix.of fun _ _ => Φ) (Matrix.of fun _ _ => Φ) 0
  have hΦmat_det : Φmat.det = Φ ^ 2 := by
    let e2 : Fin 2 ≃ Unit ⊕ Unit :=
      { toFun := fun i => if i = 0 then Sum.inl () else Sum.inr ()
        invFun := fun | Sum.inl () => 0 | Sum.inr () => 1
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun | Sum.inl () => rfl | Sum.inr () => rfl }
    rw [← det_submatrix_equiv_char2 e2 e2, Matrix.det_fin_two]
    simp [Φmat, e2, sq, char2_sub_eq_add]
  -- Evaluate `(Q * M * Qᵀ).submatrix eRow eCol` as block lower-triangular!
  let Z := (Q * M * Qᵀ).submatrix eRow eCol
  have hZ_det : Z.det = (D₁ * D₂) * Φ ^ 2 * (D₁ * D₂) := by
    -- Outer 2×2 block split: top-left = `(L ⊕ U_last) × (U_top ⊕ U_last)` (`zero` top-right!), bottom-right = `diag(H₁_top, H₂_top)`!
    let Z₁₁ : Matrix ((Fin m ⊕ Fin m) ⊕ (Unit ⊕ Unit)) ((Fin m ⊕ Fin m) ⊕ (Unit ⊕ Unit)) K :=
      Matrix.fromBlocks (Matrix.fromBlocks H₁_topᵀ 0 0 H₂_topᵀ) 0
        (Matrix.of fun i j => Z (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j))) Φmat
    let Z₂₁ : Matrix (Fin m ⊕ Fin m) ((Fin m ⊕ Fin m) ⊕ (Unit ⊕ Unit)) K :=
      Matrix.of fun i j => Z (Sum.inr i) (Sum.inl j)
    let Z₂₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := Matrix.fromBlocks H₁_top 0 0 H₂_top
    have hZ_eq : Z = Matrix.fromBlocks Z₁₁ 0 Z₂₁ Z₂₂ := by
      ext x y
      rcases x with (xL | xU) | xT <;> rcases y with (yT | yU) | yL
      · -- `(L, U_top) = diag(H₁_topᵀ, H₂_topᵀ)`:
        rcases xL with r | r <;> rcases yT with c | c <;>
          simp [Z, hQMQ, eRow, eCol, Z₁₁, H₁_top, H₂_top, ← Matrix.transpose_mul, hPH1_top, hPH2_top]
      · -- `(L, U_last) = 0` (`ψ_j ᵥ* H_j = 0`!):
        rcases xL with r | r <;> rcases yU with ⟨⟩ | ⟨⟩ <;>
          simp [Z, hQMQ, eRow, eCol, Z₁₁, ← Matrix.transpose_mul, hPH1_last, hPH2_last]
      · -- `(L, L) = 0`:
        simp [Z, hQMQ, eRow, eCol]
      · -- `(U_last, U_top)`: untouched (`rfl`)
        rfl
      · -- `(U_last, U_last) = Φmat`:
        rcases xU with ⟨⟩ | ⟨⟩ <;> rcases yU with ⟨⟩ | ⟨⟩ <;>
          simp [Z, hQMQ, eRow, eCol, Z₁₁, Φmat, hB11_0, hB22_0, hB12_Φ, hB21_Φ]
      · -- `(U_last, L) = 0`:
        rcases xU with ⟨⟩ | ⟨⟩ <;> rcases yL with c | c <;>
          simp [Z, hQMQ, eRow, eCol, hPH1_last, hPH2_last]
      · -- `(U_top, U_top)`: untouched (`rfl`)
        rfl
      · -- `(U_top, U_last)`: untouched (`rfl`)
        rfl
      · -- `(U_top, L) = diag(H₁_top, H₂_top)`:
        rcases xT with r | r <;> rcases yL with c | c <;>
          simp [Z, hQMQ, eRow, eCol, Z₂₂, H₁_top, H₂_top, hPH1_top, hPH2_top]
    rw [hZ_eq, Matrix.det_fromBlocks_zero₁₂]
    have hZ11 : Z₁₁.det = (D₁ * D₂) * Φ ^ 2 := by
      simp only [Z₁₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, hH1_top_det, hH2_top_det, hΦmat_det]
    have hZ22 : Z₂₂.det = D₁ * D₂ := by
      simp only [Z₂₂, Matrix.det_fromBlocks_zero₁₂, hH1_top_det, hH2_top_det]
    rw [hZ11, hZ22]
  have hdet_eq : (D₁ * D₂) ^ 2 * M.det = (D₁ * D₂) ^ 2 * Φ ^ 2 := by
    rw [← hconj_det, ← det_submatrix_equiv_char2 eRow eCol (Q * M * Qᵀ)]
    change Z.det = _
    rw [hZ_det]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hD1 hD2)) hdet_eq

end ZeroPfaffianCramer

end Harborth.Paper2
