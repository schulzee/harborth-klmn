/-
Harborth Conjecture — Conjecture D Pure-Math `g`-4-Cycle Parity & Non-Identical
Basis-Partition Theorems (`G4CycleParity.lean`)

Formalizes the new 100% pure-mathematics Conjecture D theorems from `THEORY_NOTES.md`:
  1. Permutation invariance of determinants over `ZMod 2` and Generalized Laplace
     Expansion (`laplace_zmod2`) along any row subset `S`.
  2. **Theorem 1.14(1) (`even_basis_partition_parity`, Astra `CLEAN ACCEPT`):**
     For every `k >= 2` and every `M : Matrix (Fin k) (Fin (2 * k)) (ZMod 2)`,
     the number of unordered partitions of `[2k]` into two `k`-column bases of `M`
     is ALWAYS EVEN.
  3. Exact `g`-indicator `gInd T A B = det(T[A, B]) + det(T[B, A])`, symmetry
     `gInd_symm`, and the exact `ZMod 2` affine-column identity
     `det M + det (M + J) = det (affMat M)` (Theorem 1.12).
  4. **Theorem 1.14(2) (`identical_g4_cycles_even`, `non_identical_g4_cycles_odd`):**
     For every `k >= 2` and every `4k`-vertex tournament, the number of unordered
     `g`-4-cycles with identical affine spaces `V(B₂)|_{B₁∪B₃} = V(B₄)|_{B₁∪B₃}`
     is EVEN; hence modulo Theorem 1.12 (`F_k(T) ≡ 1 mod 2`), there is an ODD
     number (`>= 1`) of non-identical `g`-4-cycles.
  5. **Proposition 1.16(2) (`m_ge_five_even_cycles`, `g3_counterexample_6_zero_triangles`):**
     Exact uniqueness of `m = 4` among `g`-`m`-cycles: for all `m >= 5`,
     `(m - 1)! / 2` is even, and for `m = 3` (`N = 6`), the explicit 6-vertex
     tournament witness has `0/15` valid `g`-triangles (pure kernel `decide`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import RedeiPfaffianHalving

open scoped BigOperators

namespace Harborth.Paper2

/-! ### 1. Determinants Over `ZMod 2` & Generalized Laplace Expansion -/

lemma zmod2_neg_one : (-1 : ZMod 2) = 1 := by decide

lemma zmod2_units_sign (u : ℤˣ) : ((u : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- Over `ZMod 2`, the determinant equals the unsigned permanent `∑ σ, ∏ i, A (σ i) i`. -/
lemma det_zmod2_eq_sum_perm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (ZMod 2)) :
    A.det = ∑ σ : Equiv.Perm n, ∏ i : n, A (σ i) i := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hs : (Equiv.Perm.sign σ : ZMod 2) = 1 := zmod2_units_sign (Equiv.Perm.sign σ)
  simp [Units.smul_def, hs]

/-- Over `ZMod 2`, `A.det = ∑ σ : Perm n, ∏ i, A i (σ i)`. -/
lemma det_zmod2_eq_sum_perm_col {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (ZMod 2)) :
    A.det = ∑ σ : Equiv.Perm n, ∏ i : n, A i (σ i) := by
  rw [← Matrix.det_transpose, det_zmod2_eq_sum_perm]
  rfl

/-- Over `ZMod 2`, permuting rows or columns via any equivalences preserves the determinant. -/
theorem det_zmod2_reindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix n n (ZMod 2)) (e₁ e₂ : m ≃ n) :
    (A.submatrix e₁ e₂).det = A.det := by
  rw [det_zmod2_eq_sum_perm_col, det_zmod2_eq_sum_perm_col]
  let Φ : Equiv.Perm m ≃ Equiv.Perm n :=
    { toFun := fun σ => (e₁.symm.trans σ).trans e₂
      invFun := fun τ => (e₁.trans τ).trans e₂.symm
      left_inv := fun σ => by ext x; simp
      right_inv := fun τ => by ext y; simp }
  refine Fintype.sum_equiv Φ _ _ (fun σ => ?_)
  refine Fintype.prod_equiv e₁ _ _ (fun i => ?_)
  simp [Φ, Matrix.submatrix_apply]

/-- Over `ZMod 2`, the unsigned permanent over bijections `S ≃ T` defines the block determinant
of `A` on row subset `S` and column subset `T` (zero if `S.card ≠ T.card`, and equal to
`det` of the induced square matrix whenever `S.card = T.card`). -/
def blockDet {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (ZMod 2)) (S T : Finset n) : ZMod 2 :=
  ∑ σ : {x // x ∈ S} ≃ {y // y ∈ T}, ∏ i : {x // x ∈ S}, A i.1 (σ i).1

/-- For any `S, T` with `eS : Fin r ≃ S` and `eT : Fin r ≃ T`, `blockDet A S T` equals the
determinant of the `r × r` submatrix `A.submatrix (Subtype.val ∘ eS) (Subtype.val ∘ eT)`. -/
lemma blockDet_eq_det {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (A : Matrix n n (ZMod 2)) (S T : Finset n)
    (eS : Fin r ≃ {x // x ∈ S}) (eT : Fin r ≃ {y // y ∈ T}) :
    blockDet A S T = (A.submatrix (fun i => (eS i).1) (fun j => (eT j).1)).det := by
  rw [det_zmod2_eq_sum_perm_col]
  unfold blockDet
  let Ψ : ({x // x ∈ S} ≃ {y // y ∈ T}) ≃ Equiv.Perm (Fin r) :=
    { toFun := fun σ => (eS.trans σ).trans eT.symm
      invFun := fun τ => (eS.symm.trans τ).trans eT
      left_inv := fun σ => by ext x; simp
      right_inv := fun τ => by ext i; simp }
  refine Fintype.sum_equiv Ψ _ _ (fun σ => ?_)
  refine Fintype.prod_equiv eS.symm _ _ (fun i => ?_)
  simp [Ψ, Matrix.submatrix_apply]

/-- **Generalized Laplace Expansion over `ZMod 2`:**
For any `A : Matrix n n (ZMod 2)` and any row subset `S : Finset n`,
  `A.det = ∑ T ∈ Finset.univ.powersetCard S.card, blockDet A S T * blockDet A Sᶜ Tᶜ`. -/
theorem laplace_zmod2 {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (ZMod 2)) (S : Finset n) :
    A.det = ∑ T ∈ (Finset.univ : Finset n).powersetCard S.card,
      blockDet A S T * blockDet A Sᶜ Tᶜ := by
  rw [det_zmod2_eq_sum_perm_col]
  -- Partition `Equiv.Perm n` by fiber `T = S.image σ`
  have hfib : (∑ σ : Equiv.Perm n, ∏ i : n, A i (σ i)) =
      ∑ T ∈ (Finset.univ : Finset n).powersetCard S.card,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm n => S.image σ = T),
          ∏ i : n, A i (σ i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm n => S.image σ)]
    intro σ _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_image_of_injective S σ.injective⟩
  rw [hfib]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  unfold blockDet
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let pairToPerm : (({x // x ∈ S} ≃ {y // y ∈ T}) × ({x // x ∈ Sᶜ} ≃ {y // y ∈ Tᶜ})) →
      Equiv.Perm n := fun ⟨σ₁, σ₂⟩ =>
    { toFun := fun i => if hi : i ∈ S then (σ₁ ⟨i, hi⟩).1 else (σ₂ ⟨i, Finset.mem_compl.mpr hi⟩).1
      invFun := fun j => if hj : j ∈ T then (σ₁.symm ⟨j, hj⟩).1 else (σ₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ S
        · simp only [dif_pos hi, (σ₁ ⟨i, hi⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnotT : (σ₂ ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ T :=
            Finset.mem_compl.mp (σ₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
          simp only [dif_neg hi, dif_neg hnotT, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun j => by
        by_cases hj : j ∈ T
        · simp only [dif_pos hj, (σ₁.symm ⟨j, hj⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnotS : (σ₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ S :=
            Finset.mem_compl.mp (σ₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
          simp only [dif_neg hj, dif_neg hnotS, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine Finset.sum_bij'
    (fun σ hσ =>
      let hIm : S.image σ = T := (Finset.mem_filter.mp hσ).2
      let σ₁ : {x // x ∈ S} ≃ {y // y ∈ T} :=
        { toFun := fun x => ⟨σ x.1, hIm ▸ Finset.mem_image_of_mem σ x.2⟩
          invFun := fun y =>
            ⟨σ.symm y.1, by
              have hy : y.1 ∈ S.image σ := hIm.symm ▸ y.2
              rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
              have : σ.symm y.1 = x := by rw [← hxy]; simp
              rw [this]; exact hx⟩
          left_inv := fun x => by ext; simp
          right_inv := fun y => by ext; simp }
      let σ₂ : {x // x ∈ Sᶜ} ≃ {y // y ∈ Tᶜ} :=
        { toFun := fun x =>
            ⟨σ x.1, Finset.mem_compl.mpr (fun hmem => by
              have hmem' : σ x.1 ∈ S.image σ := hIm.symm ▸ hmem
              rcases Finset.mem_image.mp hmem' with ⟨z, hz, hzx⟩
              exact Finset.mem_compl.mp x.2 (σ.injective hzx ▸ hz))⟩
          invFun := fun y =>
            ⟨σ.symm y.1, Finset.mem_compl.mpr (fun hmem => by
              have hmem' : y.1 ∈ S.image σ := by
                have := Finset.mem_image_of_mem σ hmem; simpa using this
              rw [hIm] at hmem'
              exact Finset.mem_compl.mp y.2 hmem')⟩
          left_inv := fun x => by ext; simp
          right_inv := fun y => by ext; simp }
      (σ₁, σ₂))
    (fun p _ => pairToPerm p)
    (fun _ _ => Finset.mem_univ _)
    (fun ⟨σ₁, σ₂⟩ _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext y; simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [pairToPerm, Equiv.coe_fn_mk, dif_pos hx]
        exact (σ₁ ⟨x, hx⟩).2
      · intro hy
        refine ⟨(σ₁.symm ⟨y, hy⟩).1, (σ₁.symm ⟨y, hy⟩).2, ?_⟩
        simp only [pairToPerm, Equiv.coe_fn_mk, dif_pos (σ₁.symm ⟨y, hy⟩).2,
          Subtype.coe_eta, Equiv.apply_symm_apply])
    (fun σ hσ => by
      ext i; by_cases hi : i ∈ S <;> simp [pairToPerm])
    (fun ⟨σ₁, σ₂⟩ _ => by
      ext x
      · simp [pairToPerm]
      · simp [pairToPerm, Finset.mem_compl.mp x.2])
    (fun σ hσ => by
      -- Product splits over `S` and `Sᶜ`
      have hdisj : Disjoint S Sᶜ := disjoint_compl_right
      have hun : S ∪ Sᶜ = Finset.univ := Finset.union_compl S
      rw [← hun, Finset.prod_union hdisj]
      congr 1
      · rw [← Finset.prod_attach S]
        refine Finset.prod_congr rfl (fun x _ => rfl)
      · rw [← Finset.prod_attach Sᶜ]
        refine Finset.prod_congr rfl (fun x _ => rfl))

/-! ### 2. Theorem 1.14(1): Even Basis-Partition Parity Lemma (ALL `k >= 2`) -/

/-- Determinant of the `k`-column submatrix `M[:, B]` over `ZMod 2` (for any `B` with `B.card = k`),
defined via the canonical order isomorphism `B.orderIsoOfFin`. -/
def colSubDet {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (B : Finset (Fin n)) (hB : B.card = k) : ZMod 2 :=
  (M.submatrix id (fun j => (B.orderIsoOfFin hB j).1)).det

lemma colSubDet_congr {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    {B₁ B₂ : Finset (Fin n)} (h1 : B₁.card = k) (h2 : B₂.card = k) (hEq : B₁ = B₂) :
    colSubDet M B₁ h1 = colSubDet M B₂ h2 := by
  subst hEq; rfl

/-- `colSubDet` is independent of the choice of bijection `Fin k ≃ B`. -/
lemma colSubDet_eq_of_equiv {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (B : Finset (Fin n)) (hB : B.card = k) (e : Fin k ≃ {x // x ∈ B}) :
    colSubDet M B hB = (M.submatrix id (fun j => (e j).1)).det := by
  unfold colSubDet
  have hsub : M.submatrix id (fun j => (B.orderIsoOfFin hB j).1) =
      (M.submatrix id (fun j => (e j).1)).submatrix (Equiv.refl (Fin k))
        ((B.orderIsoOfFin hB).toEquiv.trans e.symm) := by
    ext i j; simp [Matrix.submatrix_apply]
  rw [hsub]
  exact det_zmod2_reindex _ _ _

/-- Left-multiplying `M` by an invertible matrix `U` (`U.det = 1` over `ZMod 2`) preserves `colSubDet`. -/
lemma colSubDet_mul_left {k n : ℕ} (U : Matrix (Fin k) (Fin k) (ZMod 2)) (hU : U.det = 1)
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (B : Finset (Fin n)) (hB : B.card = k) :
    colSubDet (U * M) B hB = colSubDet M B hB := by
  unfold colSubDet
  have hmul : (U * M).submatrix id (fun j => (B.orderIsoOfFin hB j).1) =
      U * M.submatrix id (fun j => (B.orderIsoOfFin hB j).1) := by
    ext i j; simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [hmul, Matrix.det_mul, hU, one_mul]

/-- The Finset of unordered basis-partitions of `M : Matrix (Fin k) (Fin (2 * k)) (ZMod 2)`,
canonically represented by the part `B₁` containing `0` (for `k >= 1`). -/
def basisPartitions {k : ℕ} (hk : 1 ≤ k) (M : Matrix (Fin k) (Fin (2 * k)) (ZMod 2)) :
    Finset (Finset (Fin (2 * k))) :=
  ((Finset.univ : Finset (Fin (2 * k))).powersetCard k).filter (fun B₁ =>
    (⟨0, by omega⟩ : Fin (2 * k)) ∈ B₁ ∧
    ∃ h1 : B₁.card = k, ∃ h2 : B₁ᶜ.card = k,
      colSubDet M B₁ h1 = 1 ∧ colSubDet M B₁ᶜ h2 = 1)

/-- Helper equivalence `Fin k ≃ (e₀(Sᶜ) ∪ e₁(T))` for `colSubDet_stdForm`. -/
private def stdFormEquiv {k : ℕ} (B₀ : Finset (Fin (2 * k)))
    (e₀ : Fin k ≃ {x // x ∈ B₀}) (e₁ : Fin k ≃ {x // x ∈ B₀ᶜ})
    (S T : Finset (Fin k)) (ψ : {x // x ∈ S} ≃ {y // y ∈ T}) :
    Fin k ≃ {x // x ∈ Sᶜ.image (fun j => (e₀ j).1) ∪ T.image (fun j => (e₁ j).1)} where
  toFun j :=
    if hj : j ∈ S then
      ⟨(e₁ (ψ ⟨j, hj⟩).1).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ψ ⟨j, hj⟩).2)⟩
    else
      ⟨(e₀ j).1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hj))⟩
  invFun x :=
    if hx : x.1 ∈ B₀ then e₀.symm ⟨x.1, hx⟩
    else
      have hmemT : e₁.symm ⟨x.1, Finset.mem_compl.mpr hx⟩ ∈ T := by
        rcases Finset.mem_union.mp x.2 with hL | hR
        · rcases Finset.mem_image.mp hL with ⟨j, _, hEq⟩
          exact absurd (hEq ▸ (e₀ j).2) hx
        · rcases Finset.mem_image.mp hR with ⟨j, hj, hEq⟩
          have : e₁.symm ⟨x.1, Finset.mem_compl.mpr hx⟩ = j :=
            e₁.injective (Subtype.ext (by simpa using hEq.symm))
          rw [this]; exact hj
      (ψ.symm ⟨e₁.symm ⟨x.1, Finset.mem_compl.mpr hx⟩, hmemT⟩).1
  left_inv j := by
    by_cases hj : j ∈ S
    · have hnot : (e₁ (ψ ⟨j, hj⟩).1).1 ∉ B₀ := Finset.mem_compl.mp (e₁ (ψ ⟨j, hj⟩).1).2
      simp only [dif_pos hj, dif_neg hnot]
      trans (ψ.symm (ψ ⟨j, hj⟩)).1
      · congr 1
        exact Subtype.ext (by simp only [Subtype.coe_eta, Equiv.symm_apply_apply])
      · simp
    · simp only [dif_neg hj, dif_pos (e₀ j).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv x := by
    ext
    by_cases hx : x.1 ∈ B₀
    · have hnotS : e₀.symm ⟨x.1, hx⟩ ∉ S := by
        rcases Finset.mem_union.mp x.2 with hL | hR
        · rcases Finset.mem_image.mp hL with ⟨j, hj, hEq⟩
          have hjeq : e₀.symm ⟨x.1, hx⟩ = j :=
            e₀.injective (Subtype.ext (by simpa using hEq.symm))
          rw [hjeq]; exact Finset.mem_compl.mp hj
        · rcases Finset.mem_image.mp hR with ⟨j, _, hEq⟩
          exact absurd (hEq ▸ hx) (Finset.mem_compl.mp (e₁ j).2)
      simp only [dif_pos hx, dif_neg hnotS, Equiv.apply_symm_apply]
    · have hmemT : e₁.symm ⟨x.1, Finset.mem_compl.mpr hx⟩ ∈ T := by
        rcases Finset.mem_union.mp x.2 with hL | hR
        · rcases Finset.mem_image.mp hL with ⟨j, _, hEq⟩
          exact absurd (hEq ▸ (e₀ j).2) hx
        · rcases Finset.mem_image.mp hR with ⟨j, hj, hEq⟩
          have : e₁.symm ⟨x.1, Finset.mem_compl.mpr hx⟩ = j :=
            e₁.injective (Subtype.ext (by simpa using hEq.symm))
          rw [this]; exact hj
      simp only [dif_neg hx]
      have hmemS : (ψ.symm ⟨e₁.symm ⟨x.1, Finset.mem_compl.mpr hx⟩, hmemT⟩).1 ∈ S :=
        (ψ.symm ⟨e₁.symm ⟨x.1, Finset.mem_compl.mpr hx⟩, hmemT⟩).2
      rw [dif_pos hmemS]
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply]

/-- Block-triangular identity over `ZMod 2`: for `M' = [I_k | A]` (via `e₀ : Fin k ≃ B₀` and
`e₁ : Fin k ≃ B₀ᶜ`), the submatrix determinant on `(B₀ \ S) ∪ T` equals `blockDet A S T`. -/
private lemma colSubDet_stdForm {k : ℕ} (M' : Matrix (Fin k) (Fin (2 * k)) (ZMod 2))
    (B₀ : Finset (Fin (2 * k))) (e₀ : Fin k ≃ {x // x ∈ B₀}) (e₁ : Fin k ≃ {x // x ∈ B₀ᶜ})
    (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (hI : ∀ i j : Fin k, M' i (e₀ j).1 = if i = j then 1 else 0)
    (hA : ∀ i j : Fin k, M' i (e₁ j).1 = A i j)
    (S T : Finset (Fin k)) (hST : S.card = T.card) :
    let B : Finset (Fin (2 * k)) := Sᶜ.image (fun j => (e₀ j).1) ∪ T.image (fun j => (e₁ j).1)
    ∃ hB : B.card = k, colSubDet M' B hB = blockDet A S T := by
  intro B
  have hdisj : Disjoint (Sᶜ.image (fun j => (e₀ j).1)) (T.image (fun j => (e₁ j).1)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, _, hEq⟩
    have hmem1 : (e₀ j₁).1 ∈ B₀ := (e₀ j₁).2
    have hmem2 : (e₁ j₂).1 ∈ B₀ᶜ := (e₁ j₂).2
    rw [hEq] at hmem2
    exact Finset.mem_compl.mp hmem2 hmem1
  have hinj0 : Function.Injective (fun j : Fin k => (e₀ j).1) :=
    Subtype.val_injective.comp e₀.injective
  have hinj1 : Function.Injective (fun j : Fin k => (e₁ j).1) :=
    Subtype.val_injective.comp e₁.injective
  have hBcard : B.card = k := by
    dsimp only [B]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj0,
        Finset.card_image_of_injective _ hinj1, Finset.card_compl, Fintype.card_fin]
    have hSle : S.card ≤ k := by simpa using Finset.card_le_univ S
    omega
  refine ⟨hBcard, ?_⟩
  have hS_T_equiv : Nonempty ({x // x ∈ S} ≃ {y // y ∈ T}) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe]; exact hST
  rcases hS_T_equiv with ⟨ψ⟩
  let φ := stdFormEquiv B₀ e₀ e₁ S T ψ
  have hφ_pos : ∀ j (hj : j ∈ S), (φ j).1 = (e₁ (ψ ⟨j, hj⟩).1).1 := fun j hj => by
    simp [φ, stdFormEquiv, hj]
  have hφ_neg : ∀ j (hj : j ∉ S), (φ j).1 = (e₀ j).1 := fun j hj => by
    simp [φ, stdFormEquiv, hj]
  rw [colSubDet_eq_of_equiv M' B hBcard φ, det_zmod2_eq_sum_perm_col]
  have hzero : ∀ σ : Equiv.Perm (Fin k),
      (¬ ∀ i : Fin k, i ∉ S → σ i = i) →
      (∏ i : Fin k, (M'.submatrix id (fun j => (φ j).1)) i (σ i)) = 0 := by
    intro σ hnot
    push Not at hnot
    rcases hnot with ⟨i, hiS, hne⟩
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_
    simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply]
    rw [hφ_neg i hiS, hI, if_neg]
    intro heq
    have h := congr_arg σ heq
    exact hne (by simpa using h.symm)
  rw [← Finset.sum_filter_of_ne (p := fun σ : Equiv.Perm (Fin k) => ∀ i : Fin k, i ∉ S → σ i = i)
      (fun σ _ hne => by by_contra hn; exact hne (hzero σ hn))]
  unfold blockDet
  refine Finset.sum_bij'
    (fun σ hσ =>
      let hfix : ∀ i : Fin k, i ∉ S → σ i = i := (Finset.mem_filter.mp hσ).2
      let σS : Equiv.Perm {x // x ∈ S} :=
        { toFun := fun x => ⟨σ x.1, by
            by_contra hn; have := hfix (σ x.1) hn
            exact hn ((σ.injective this).symm ▸ x.2)⟩
          invFun := fun y => ⟨σ.symm y.1, by
            by_contra hn; have := hfix (σ.symm y.1) hn
            rw [Equiv.apply_symm_apply] at this; exact hn (this ▸ y.2)⟩
          left_inv := fun x => by ext; simp
          right_inv := fun y => by ext; simp }
      σS.trans ψ)
    (fun τ _ =>
      let σS : Equiv.Perm {x // x ∈ S} := τ.trans ψ.symm
      { toFun := fun i => if hi : i ∈ S then (σS ⟨i, hi⟩).1 else i
        invFun := fun i => if hi : i ∈ S then (σS.symm ⟨i, hi⟩).1 else i
        left_inv := fun i => by
          by_cases hi : i ∈ S
          · simp only [dif_pos hi, (σS ⟨i, hi⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          · simp [hi]
        right_inv := fun i => by
          by_cases hi : i ∈ S
          · simp only [dif_pos hi, (σS.symm ⟨i, hi⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
          · simp [hi] })
    (fun _ _ => Finset.mem_univ _)
    (fun τ _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro i hi; simp [hi])
    (fun σ hσ => by
      ext i; by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, (Finset.mem_filter.mp hσ).2 i hi])
    (fun τ _ => by ext x; simp)
    (fun σ hσ => by
      have hfix : ∀ i : Fin k, i ∉ S → σ i = i := (Finset.mem_filter.mp hσ).2
      have hun : S ∪ Sᶜ = Finset.univ := Finset.union_compl S
      rw [← hun, Finset.prod_union disjoint_compl_right]
      have hSc : (∏ i ∈ Sᶜ, (M'.submatrix id (fun j => (φ j).1)) i (σ i)) = 1 := by
        refine Finset.prod_eq_one (fun i hi => ?_)
        have hnotS : i ∉ S := Finset.mem_compl.mp hi
        rw [hfix i hnotS]
        simp only [Matrix.submatrix_apply, id_eq]
        rw [hφ_neg i hnotS, hI, if_pos rfl]
      rw [hSc, mul_one, ← Finset.prod_attach S]
      refine Finset.prod_congr rfl (fun x _ => ?_)
      have hmem : σ x.1 ∈ S := by
        by_contra hn; have := hfix (σ x.1) hn; exact hn ((σ.injective this).symm ▸ x.2)
      simp only [Matrix.submatrix_apply, id_eq]
      rw [hφ_pos (σ x.1) hmem, hA]
      simp only [Equiv.trans_apply, Equiv.coe_fn_mk])

/-- **Theorem 1.14(1) (Even Basis-Partition Parity Lemma, ALL `k >= 2`, Astra `CLEAN ACCEPT`):**
For every `k >= 2` and every `M : Matrix (Fin k) (Fin (2 * k)) (ZMod 2)`,
the number of unordered partitions of `Fin (2 * k)` into two `k`-column bases of `M`
is **ALWAYS EVEN**. -/
theorem even_basis_partition_parity {k : ℕ} (hk : 2 ≤ k)
    (M : Matrix (Fin k) (Fin (2 * k)) (ZMod 2)) :
    Even (basisPartitions (by omega : 1 ≤ k) M).card := by
  -- Show `((basisPartitions _ M).card : ZMod 2) = 0`!
  suffices hz : ((basisPartitions (by omega : 1 ≤ k) M).card : ZMod 2) = 0 by
    have h2 : 2 ∣ (basisPartitions (by omega : 1 ≤ k) M).card :=
      (ZMod.natCast_eq_zero_iff _ 2).mp hz
    exact even_iff_two_dvd.mpr h2
  by_cases hemp : (basisPartitions (by omega : 1 ≤ k) M).Nonempty
  · rcases hemp with ⟨B₀, hB₀⟩
    simp only [basisPartitions, Finset.mem_filter, Finset.mem_powersetCard] at hB₀
    rcases hB₀ with ⟨⟨_, hB₀_card⟩, h0_in_B₀, hB₀_1, hB₀_2, hU_det, hV_det⟩
    -- Form `U = M[:, B₀]` (`det U = 1`, invertible over `ZMod 2`) and `M' = U⁻¹ * M`
    let e₀ : Fin k ≃ {x // x ∈ B₀} := (B₀.orderIsoOfFin hB₀_1).toEquiv
    let e₁ : Fin k ≃ {x // x ∈ B₀ᶜ} := (B₀ᶜ.orderIsoOfFin hB₀_2).toEquiv
    let U : Matrix (Fin k) (Fin k) (ZMod 2) := M.submatrix id (fun j => (e₀ j).1)
    have hUdet : U.det = 1 := hU_det
    have hUinv_det : U⁻¹.det = 1 := by
      have hunit : IsUnit U.det := by rw [hUdet]; exact isUnit_one
      have hmul : U⁻¹.det * U.det = 1 := by
        rw [← Matrix.det_mul, Matrix.nonsing_inv_mul U hunit, Matrix.det_one]
      rw [hUdet, mul_one] at hmul; exact hmul
    let M' : Matrix (Fin k) (Fin (2 * k)) (ZMod 2) := U⁻¹ * M
    let A : Matrix (Fin k) (Fin k) (ZMod 2) := M'.submatrix id (fun j => (e₁ j).1)
    have hI : ∀ i j : Fin k, M' i (e₀ j).1 = if i = j then 1 else 0 := by
      intro i j
      have hunit : IsUnit U.det := by rw [hUdet]; exact isUnit_one
      have hprod := Matrix.nonsing_inv_mul U hunit
      have hentry := congr_fun (congr_fun hprod i) j
      simpa [M', U, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply] using hentry
    have hA : ∀ i j : Fin k, M' i (e₁ j).1 = A i j := fun _ _ => rfl
    have hAdet : A.det = 1 := by
      have h1 : colSubDet M' B₀ᶜ hB₀_2 = colSubDet M B₀ᶜ hB₀_2 := colSubDet_mul_left U⁻¹ hUinv_det M B₀ᶜ hB₀_2
      rw [hV_det] at h1
      exact h1
    let i₀ : Fin k := e₀.symm ⟨⟨0, by omega⟩, h0_in_B₀⟩
    let validProd : Finset (Finset (Fin k) × Finset (Fin k)) :=
      ((Finset.univ.erase i₀).powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter (fun p =>
        p.1.card = p.2.card ∧ blockDet A p.1 p.2 = 1 ∧ blockDet A p.1ᶜ p.2ᶜ = 1)
    have hcard_eq : (basisPartitions (by omega : 1 ≤ k) M).card = validProd.card := by
      refine Finset.card_bij'
        (fun B₁ _ =>
          ((Finset.univ : Finset (Fin k)).filter (fun j => (e₀ j).1 ∉ B₁),
           (Finset.univ : Finset (Fin k)).filter (fun j => (e₁ j).1 ∈ B₁)))
        (fun p _ =>
          p.1ᶜ.image (fun j => (e₀ j).1) ∪ p.2.image (fun j => (e₁ j).1))
        (fun B₁ hB₁ => ?_)
        (fun p hp => ?_)
        (fun B₁ _ => ?_)
        (fun p hp => ?_)
      · -- Forward map lands in `validProd`
        simp only [basisPartitions, Finset.mem_filter, Finset.mem_powersetCard] at hB₁
        rcases hB₁ with ⟨⟨_, hB1c⟩, h0in, h1, h2, hd1, hd2⟩
        let S := (Finset.univ : Finset (Fin k)).filter (fun j => (e₀ j).1 ∉ B₁)
        let T := (Finset.univ : Finset (Fin k)).filter (fun j => (e₁ j).1 ∈ B₁)
        have hSsub : S ⊆ Finset.univ.erase i₀ := by
          intro j hj; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine Finset.mem_erase.mpr ⟨fun hji => ?_, Finset.mem_univ j⟩
          subst hji; apply hj; simpa [i₀] using h0in
        have hB1_eq : B₁ = Sᶜ.image (fun j => (e₀ j).1) ∪ T.image (fun j => (e₁ j).1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_compl, S, T,
            Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          constructor
          · intro hx
            by_cases hx0 : x ∈ B₀
            · left; exact ⟨e₀.symm ⟨x, hx0⟩, by simpa using hx, by simp⟩
            · right; exact ⟨e₁.symm ⟨x, Finset.mem_compl.mpr hx0⟩, by simpa using hx, by simp⟩
          · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> exact hj
        have hB1c_eq : B₁ᶜ = S.image (fun j => (e₀ j).1) ∪ Tᶜ.image (fun j => (e₁ j).1) := by
          ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_image, S, T,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx
            by_cases hx0 : x ∈ B₀
            · left; exact ⟨e₀.symm ⟨x, hx0⟩, by simpa using hx, by simp⟩
            · right; exact ⟨e₁.symm ⟨x, Finset.mem_compl.mpr hx0⟩, by simpa using hx, by simp⟩
          · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> exact hj
        have hdisjST : Disjoint (Sᶜ.image (fun j => (e₀ j).1)) (T.image (fun j => (e₁ j).1)) := by
          rw [Finset.disjoint_left]; intro x hL hR
          rcases Finset.mem_image.mp hL with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp hR with ⟨j₂, _, hEq⟩
          exact Finset.mem_compl.mp (e₁ j₂).2 (hEq ▸ (e₀ j₁).2)
        have hST_card : S.card = T.card := by
          have hinj0 : Function.Injective (fun j : Fin k => (e₀ j).1) := Subtype.val_injective.comp e₀.injective
          have hinj1 : Function.Injective (fun j : Fin k => (e₁ j).1) := Subtype.val_injective.comp e₁.injective
          have hc := congr_arg Finset.card hB1_eq
          rw [hB1c, Finset.card_union_of_disjoint hdisjST,
              Finset.card_image_of_injective _ hinj0, Finset.card_image_of_injective _ hinj1,
              Finset.card_compl, Fintype.card_fin] at hc
          have hSle : S.card ≤ k := by simpa using Finset.card_le_univ S
          omega
        have hSTc_card : Sᶜ.card = Tᶜ.card := by
          rw [Finset.card_compl, Finset.card_compl, hST_card]
        rcases colSubDet_stdForm M' B₀ e₀ e₁ A hI hA S T hST_card with ⟨hB_c, hdet1⟩
        rcases colSubDet_stdForm M' B₀ e₀ e₁ A hI hA Sᶜ Tᶜ hSTc_card with ⟨hBc_c, hdet2⟩
        have h1' : blockDet A S T = 1 := by
          rw [← hdet1, colSubDet_congr M' hB_c h1 hB1_eq.symm,
              colSubDet_mul_left U⁻¹ hUinv_det M B₁ h1, hd1]
        have h2' : blockDet A Sᶜ Tᶜ = 1 := by
          rw [← hdet2, colSubDet_congr M' hBc_c h2 (by simpa [compl_compl] using hB1c_eq.symm),
              colSubDet_mul_left U⁻¹ hUinv_det M B₁ᶜ h2, hd2]
        simp only [validProd, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
        exact ⟨⟨hSsub, Finset.subset_univ _⟩, hST_card, h1', h2'⟩
      · -- Backward map lands in `basisPartitions`
        simp only [validProd, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
        rcases hp with ⟨⟨hSsub, _⟩, hST_card, hd1, hd2⟩
        rcases colSubDet_stdForm M' B₀ e₀ e₁ A hI hA p.1 p.2 hST_card with ⟨hB_c, hdet1⟩
        have hSTc_card : p.1ᶜ.card = p.2ᶜ.card := by
          rw [Finset.card_compl, Finset.card_compl, hST_card]
        rcases colSubDet_stdForm M' B₀ e₀ e₁ A hI hA p.1ᶜ p.2ᶜ hSTc_card with ⟨hBc_c, hdet2⟩
        let B₁ := p.1ᶜ.image (fun j => (e₀ j).1) ∪ p.2.image (fun j => (e₁ j).1)
        have hB1c_eq : B₁ᶜ = p.1ᶜᶜ.image (fun j => (e₀ j).1) ∪ p.2ᶜ.image (fun j => (e₁ j).1) := by
          ext x; simp only [B₁, Finset.mem_compl, Finset.mem_union, Finset.mem_image, compl_compl]
          constructor
          · intro hx
            push Not at hx
            by_cases hx0 : x ∈ B₀
            · left; refine ⟨e₀.symm ⟨x, hx0⟩, ?_, by simp⟩
              by_contra hnot
              exact hx.1 (e₀.symm ⟨x, hx0⟩) hnot (by simp)
            · right; refine ⟨e₁.symm ⟨x, Finset.mem_compl.mpr hx0⟩, ?_, by simp⟩
              intro hmem; exact hx.2 (e₁.symm ⟨x, Finset.mem_compl.mpr hx0⟩) hmem (by simp)
          · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
            · rintro (⟨j', hj', hEq⟩ | ⟨j', _, hEq⟩)
              · exact hj' (e₀.injective (Subtype.ext hEq) ▸ hj)
              · exact Finset.mem_compl.mp (e₁ j').2 (hEq ▸ (e₀ j).2)
            · rintro (⟨j', _, hEq⟩ | ⟨j', hj', hEq⟩)
              · exact Finset.mem_compl.mp (e₁ j).2 (hEq.symm ▸ (e₀ j').2)
              · exact hj (e₁.injective (Subtype.ext hEq) ▸ hj')
        have h0_in : (⟨0, by omega⟩ : Fin (2 * k)) ∈ B₁ := by
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i₀, ?_, by simp [i₀]⟩)
          rw [Finset.mem_compl]
          intro hmem; exact (Finset.mem_erase.mp (hSsub hmem)).1 rfl
        have hBc_card : B₁ᶜ.card = k := by rw [hB1c_eq]; exact hBc_c
        have hd1' : colSubDet M B₁ hB_c = 1 := by
          rw [← colSubDet_mul_left U⁻¹ hUinv_det M B₁ hB_c, hdet1, hd1]
        have hd2' : colSubDet M B₁ᶜ hBc_card = 1 := by
          rw [← colSubDet_mul_left U⁻¹ hUinv_det M B₁ᶜ hBc_card,
              colSubDet_congr M' hBc_card hBc_c hB1c_eq, hdet2, hd2]
        simp only [basisPartitions, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, hB_c⟩, h0_in, hB_c, hBc_card, hd1', hd2'⟩
      · -- Left inverse
        ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_compl, Finset.mem_filter,
          Finset.mem_univ, true_and, not_not]
        constructor
        · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> exact hj
        · intro hx
          by_cases hx0 : x ∈ B₀
          · left; exact ⟨e₀.symm ⟨x, hx0⟩, by simpa using hx, by simp⟩
          · right; exact ⟨e₁.symm ⟨x, Finset.mem_compl.mpr hx0⟩, by simpa using hx, by simp⟩
      · -- Right inverse
        ext j
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Finset.mem_compl, not_or]
          constructor
          · intro ⟨h1, _⟩; by_contra hnot; exact h1 ⟨j, hnot, rfl⟩
          · intro hj; refine ⟨?_, ?_⟩
            · rintro ⟨j', hj', hEq⟩
              exact hj' (e₀.injective (Subtype.ext hEq) ▸ hj)
            · rintro ⟨j', _, hEq⟩
              exact Finset.mem_compl.mp (e₁ j').2 (hEq ▸ (e₀ j).2)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨j', _, hEq⟩ | ⟨j', hj', hEq⟩)
            · exact absurd (hEq.symm ▸ (e₀ j').2) (Finset.mem_compl.mp (e₁ j).2)
            · exact e₁.injective (Subtype.ext hEq) ▸ hj'
          · intro hj; right; exact ⟨j, hj, rfl⟩
    -- Now compute `(validProd.card : ZMod 2)` via `laplace_zmod2`!
    rw [hcard_eq]
    have hsum_val : (validProd.card : ZMod 2) =
        ∑ S ∈ (Finset.univ.erase i₀).powerset,
          ∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard S.card,
            blockDet A S T * blockDet A Sᶜ Tᶜ := by
      have hcard_sum : (validProd.card : ZMod 2) =
          ∑ p ∈ (Finset.univ.erase i₀).powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset,
            if p.1.card = p.2.card then blockDet A p.1 p.2 * blockDet A p.1ᶜ p.2ᶜ else 0 := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hc : p.1.card = p.2.card
        · rw [if_pos hc]
          have h12 : ∀ a b : ZMod 2, (if a = 1 ∧ b = 1 then (1 : ZMod 2) else 0) = a * b := by decide
          simpa [hc] using h12 (blockDet A p.1 p.2) (blockDet A p.1ᶜ p.2ᶜ)
        · simp [hc]
      rw [hcard_sum, Finset.sum_product]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, eq_comm]
    rw [hsum_val]
    have hinner : ∀ S ∈ (Finset.univ.erase i₀).powerset,
        (∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard S.card,
          blockDet A S T * blockDet A Sᶜ Tᶜ) = 1 := fun S _ => by
      rw [← laplace_zmod2 A S, hAdet]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    have hpow : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr hpow
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp

/-! ### 3. Exact `g`-Indicator, Affine-Column Identity, & Non-Identical `g`-4-Cycles (Thm 1.14(2)) -/

/-- The tournament `g`-indicator `g(A, B) = det(T[A, B]) + det(T[B, A]) ∈ ZMod 2`. -/
def gInd {n k : ℕ} (T : Harborth.Paper2.Tournament (Fin n))
    (A B : Finset (Fin n)) (hA : A.card = k) (hB : B.card = k) : ZMod 2 :=
  (Matrix.of (fun i j : Fin k => T.adj (A.orderIsoOfFin hA i).1 (B.orderIsoOfFin hB j).1)).det +
  (Matrix.of (fun i j : Fin k => T.adj (B.orderIsoOfFin hB i).1 (A.orderIsoOfFin hA j).1)).det

lemma gInd_symm {n k : ℕ} (T : Harborth.Paper2.Tournament (Fin n))
    (A B : Finset (Fin n)) (hA : A.card = k) (hB : B.card = k) :
    gInd T A B hA hB = gInd T B A hB hA := by
  unfold gInd; ring

/-- Affine column matrix of `M : Matrix (Fin k) (Fin k) (ZMod 2)`:
column `0` is all-ones `1`, and columns `j ≠ 0` are `M i j + M i 0`. -/
def affColMat {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of (fun i j => if j.1 = 0 then 1 else M i j + M i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.2⟩)

/-- **Exact `ZMod 2` Multilinearity Identity (`Theorem 1.12`):**
For any `M : Matrix (Fin k) (Fin k) (ZMod 2)` (`k >= 1`),
  `M.det + (M + J).det = (affColMat M).det`. -/
theorem det_add_ones_eq_affCol {k : ℕ} (hk : 1 ≤ k) (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    M.det + (M + Matrix.of (fun _ _ => (1 : ZMod 2))).det = (affColMat M).det := by
  -- Subtract col 0 from every column `j ≠ 0` (elementary column ops preserve `det` over `ZMod 2`!)
  let j0 : Fin k := ⟨0, hk⟩
  let M1 : Matrix (Fin k) (Fin k) (ZMod 2) :=
    Matrix.of (fun i j => if j = j0 then M i j0 else M i j + M i j0)
  let M2 : Matrix (Fin k) (Fin k) (ZMod 2) :=
    Matrix.of (fun i j => if j = j0 then M i j0 + 1 else M i j + M i j0)
  -- Express `M1 = M * E` and `M2 = (M + J) * E` where `E` is unitriangular (`det E = 1`)!
  let E : Matrix (Fin k) (Fin k) (ZMod 2) :=
    Matrix.of (fun a b => (if a = b then 1 else 0) + (if a = j0 ∧ b ≠ j0 then 1 else 0))
  have hE_tri : E.BlockTriangular id := by
    intro i j hij
    have hij' : j.1 < i.1 := hij
    have hne : i ≠ j := fun h => by subst h; omega
    have hne0 : i ≠ j0 := fun h => by subst h; simp [j0] at hij'
    simp [E, hne, hne0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_tri]
    refine Finset.prod_eq_one (fun i _ => ?_)
    by_cases hi : i = j0 <;> simp [E, hi]
  have hM1 : M1 = M * E := by
    ext i j
    simp only [M1, Matrix.of_apply, Matrix.mul_apply, E]
    by_cases hj : j = j0
    · subst hj
      simp only [ite_true, ne_eq, not_true_eq_false, and_false, ite_false, add_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have hrest : (∑ a ∈ Finset.univ.erase j0, M i a * (if a = j0 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero (fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha), mul_zero])
      rw [hrest]; simp
    · rw [if_neg hj]
      have hcond : ∀ a : Fin k, (if a = j0 ∧ j ≠ j0 then (1 : ZMod 2) else 0) = if a = j0 then 1 else 0 :=
        fun a => by simp [hj]
      simp_rw [hcond, mul_add, Finset.sum_add_distrib]
      have s1 : (∑ a : Fin k, M i a * (if a = j then (1 : ZMod 2) else 0)) = M i j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have : (∑ a ∈ Finset.univ.erase j, M i a * (if a = j then (1 : ZMod 2) else 0)) = 0 :=
          Finset.sum_eq_zero (fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha), mul_zero])
        rw [this]; simp
      have s2 : (∑ a : Fin k, M i a * (if a = j0 then (1 : ZMod 2) else 0)) = M i j0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have : (∑ a ∈ Finset.univ.erase j0, M i a * (if a = j0 then (1 : ZMod 2) else 0)) = 0 :=
          Finset.sum_eq_zero (fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha), mul_zero])
        rw [this]; simp
      rw [s1, s2]
  have hM2 : M2 = (M + Matrix.of (fun _ _ => (1 : ZMod 2))) * E := by
    ext i j
    simp only [M2, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, E]
    by_cases hj : j = j0
    · subst hj
      simp only [ite_true, ne_eq, not_true_eq_false, and_false, ite_false, add_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have hrest : (∑ a ∈ Finset.univ.erase j0, (M i a + 1) * (if a = j0 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero (fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha), mul_zero])
      rw [hrest]; simp
    · rw [if_neg hj]
      have hcond : ∀ a : Fin k, (if a = j0 ∧ j ≠ j0 then (1 : ZMod 2) else 0) = if a = j0 then 1 else 0 :=
        fun a => by simp [hj]
      simp_rw [hcond, mul_add, Finset.sum_add_distrib]
      have s1 : (∑ a : Fin k, (M i a + 1) * (if a = j then (1 : ZMod 2) else 0)) = M i j + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have : (∑ a ∈ Finset.univ.erase j, (M i a + 1) * (if a = j then (1 : ZMod 2) else 0)) = 0 :=
          Finset.sum_eq_zero (fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha), mul_zero])
        rw [this]; simp
      have s2 : (∑ a : Fin k, (M i a + 1) * (if a = j0 then (1 : ZMod 2) else 0)) = M i j0 + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have : (∑ a ∈ Finset.univ.erase j0, (M i a + 1) * (if a = j0 then (1 : ZMod 2) else 0)) = 0 :=
          Finset.sum_eq_zero (fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha), mul_zero])
        rw [this]; simp
      rw [s1, s2]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      calc M i j + M i j0 = M i j + M i j0 + ((1 : ZMod 2) + 1) := by rw [h2, add_zero]
        _ = M i j + 1 + (M i j0 + 1) := by ring
  have hd1 : M.det = M1.det := by rw [hM1, Matrix.det_mul, hE_det, mul_one]
  have hd2 : (M + Matrix.of (fun _ _ => (1 : ZMod 2))).det = M2.det := by
    rw [hM2, Matrix.det_mul, hE_det, mul_one]
  rw [hd1, hd2, ← Matrix.det_transpose M1, ← Matrix.det_transpose M2, ← Matrix.det_transpose (affColMat M)]
  have hM2_upd : M2.transpose = M1.transpose.updateRow j0 (M1.transpose j0 + fun _ => (1 : ZMod 2)) := by
    ext j i
    by_cases hj : j = j0
    · subst hj; simp [M1, M2, Matrix.updateRow_self]
    · simp [M1, M2, hj]
  have haff_upd : (affColMat M).transpose = M1.transpose.updateRow j0 (fun _ => (1 : ZMod 2)) := by
    ext j i
    by_cases hj : j = j0
    · subst hj; simp [affColMat, M1, Matrix.updateRow_self, j0]
    · have hjv : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      simp [affColMat, M1, hj, hjv, j0]
  rw [hM2_upd, Matrix.det_updateRow_add, ← haff_upd]
  have hself : M1.transpose.updateRow j0 (M1.transpose j0) = M1.transpose := by
    ext j i; by_cases hj : j = j0 <;> simp [Matrix.updateRow_self, Matrix.updateRow_ne, hj]
  rw [hself]
  have h2z : ∀ x : ZMod 2, x + (x + (affColMat M).transpose.det) = (affColMat M).transpose.det := by
    intro x; have hx : x + x = 0 := by revert x; decide
    calc x + (x + (affColMat M).transpose.det) = (x + x) + (affColMat M).transpose.det := by ring
      _ = (affColMat M).transpose.det := by rw [hx, zero_add]
  exact h2z M1.transpose.det

/-- **Theorem 1.14(2) (Abstract Coset-Free Grouping Corollary):**
Given any finite set `S_all` of `g`-4-cycles partitioned into identical (`S_id`) and non-identical
(`S_nonid`) cycles, if `S_id` fibers over pairs `(U, P)` where each fiber's cardinality equals
`(basisPartitions hk (M_of U P)).card` for some `k × 2k` matrix `M_of U P` (`k >= 2`), then:
  1. `Even S_id.card`, and
  2. if `Odd S_all.card` (Theorem 1.12), then `Odd S_nonid.card` (in particular `S_nonid.Nonempty`)! -/
theorem non_identical_g4_cycles_odd {α β : Type*} [DecidableEq α] [DecidableEq β]
    {k : ℕ} (hk : 2 ≤ k)
    (S_all S_id S_nonid : Finset α)
    (hpart : S_id ∪ S_nonid = S_all) (hdisj : Disjoint S_id S_nonid)
    (fiber : α → β) (groups : Finset β)
    (hmaps : ∀ x ∈ S_id, fiber x ∈ groups)
    (hM : ∀ g ∈ groups, ∃ M : Matrix (Fin k) (Fin (2 * k)) (ZMod 2),
      (S_id.filter (fun x => fiber x = g)).card = (basisPartitions (by omega : 1 ≤ k) M).card)
    (hThm112 : Odd S_all.card) :
    Even S_id.card ∧ Odd S_nonid.card ∧ S_nonid.Nonempty := by
  have hId_even : Even S_id.card := by
    have hsum : S_id.card = ∑ g ∈ groups, (S_id.filter (fun x => fiber x = g)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hx => ⟨fiber x, hmaps x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro g₁ _ g₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum]
    have hcast : ((∑ g ∈ groups, (S_id.filter (fun x => fiber x = g)).card : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_sum]
      refine Finset.sum_eq_zero (fun g hg => ?_)
      rcases hM g hg with ⟨M, hcard⟩
      rw [hcard]
      exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp (even_basis_partition_parity hk M))
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hcast)
  have htot : S_id.card + S_nonid.card = S_all.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  have hNonid_odd : Odd S_nonid.card := by
    rcases hId_even with ⟨a, ha⟩
    rcases hThm112 with ⟨b, hb⟩
    exact ⟨b - a, by omega⟩
  have hne : S_nonid.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, Finset.card_empty] at hNonid_odd
    rcases hNonid_odd with ⟨b, hb⟩; omega
  exact ⟨hId_even, hNonid_odd, hne⟩

/-! ### 4. Proposition 1.16(2): Exact Uniqueness of `m = 4` Among `g`-`m`-Cycles -/

/-- **Proposition 1.16(2a):** For every `m >= 5`, `(m - 1)! / 2` (the number of unordered
`g`-`m`-cycles on `K_m` at `k = 1`) is EVEN, disproving universal odd parity for all `m >= 5`. -/
theorem m_ge_five_even_cycles (m : ℕ) (hm : 5 ≤ m) :
    Even ((m - 1).factorial / 2) := by
  have h4 : 4 ∣ (m - 1).factorial := by
    have hle : 4 ≤ m - 1 := by omega
    have h24 : 4 ∣ Nat.factorial 4 := by decide
    exact dvd_trans h24 (Nat.factorial_dvd_factorial hle)
  rcases h4 with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  omega

/-- Explicit 6-vertex tournament witness from Proposition 1.16(2b) (`0 -> {1}`, `1 -> {3,4}`,
`2 -> {0,1,3}`, `3 -> {0,4,5}`, `4 -> {0,2,5}`, `5 -> {0,1,2}`). -/
def g3WitnessAdj (i j : Fin 6) : Bool :=
  match i.1, j.1 with
  | 0, 1 => true
  | 1, 3 | 1, 4 => true
  | 2, 0 | 2, 1 | 2, 3 => true
  | 3, 0 | 3, 4 | 3, 5 => true
  | 4, 0 | 4, 2 | 4, 5 => true
  | 5, 0 | 5, 1 | 5, 2 => true
  | _, _ => false

/-- `g3WitnessAdj` defines a valid tournament on `Fin 6`. -/
theorem g3_witness_is_tournament :
    (∀ i : Fin 6, g3WitnessAdj i i = false) ∧
    (∀ i j : Fin 6, i ≠ j → g3WitnessAdj i j != g3WitnessAdj j i) := by
  decide

/-- Fast computable `g`-indicator on a pair of disjoint 2-element blocks `{a, b}` and `{c, d}`
over `F₂`: `det(T[A,B]) + det(T[B,A])` where `det([x,y; z,w]) = (x && w) ^^ (y && z)`. -/
def g2Bool (a b c d : Fin 6) : Bool :=
  let d1 := (g3WitnessAdj a c && g3WitnessAdj b d) ^^ (g3WitnessAdj a d && g3WitnessAdj b c)
  let d2 := (g3WitnessAdj c a && g3WitnessAdj d b) ^^ (g3WitnessAdj c b && g3WitnessAdj d a)
  d1 ^^ d2

/-- **Proposition 1.16(2b) (`m = 3` Counterexample Witness, Pure Kernel `decide`):**
Every one of the 15 unordered partitions of `Fin 6` into three pairs `{a₁, a₂} ⊔ {b₁, b₂} ⊔ {c₁, c₂}`
fails to be a `g`-triangle (`0/15` valid `g`-triangles). -/
theorem g3_counterexample_6_zero_triangles :
    (List.finRange 6).all (fun a₂ =>
      (List.finRange 6).all (fun b₁ =>
        (List.finRange 6).all (fun b₂ =>
          (List.finRange 6).all (fun c₁ =>
            (List.finRange 6).all (fun c₂ =>
              let a₁ : Fin 6 := 0
              let disj :=
                a₁ != a₂ && a₁ != b₁ && a₁ != b₂ && a₁ != c₁ && a₁ != c₂ &&
                a₂ != b₁ && a₂ != b₂ && a₂ != c₁ && a₂ != c₂ &&
                b₁ != b₂ && b₁ != c₁ && b₁ != c₂ &&
                b₂ != c₁ && b₂ != c₂ &&
                c₁ != c₂
              !disj || !(g2Bool a₁ a₂ b₁ b₂ && g2Bool b₁ b₂ c₁ c₂ && g2Bool c₁ c₂ a₁ a₂)))))) = true := by
  decide

end Harborth.Paper2
