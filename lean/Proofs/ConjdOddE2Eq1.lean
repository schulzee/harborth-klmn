/-
Paper 2 — Theorem 1.3 (Odd Case: ALL `N = 2t + 5`, `t ≥ 2`, `(2t + 1, 1)`)
(`ConjdOddE2Eq1.lean`)

Completes **Theorem 1.3** (`conjd_e2_eq_1_odd`, 100% pure mathematics over `𝔽₂(w)` and `ℚ(w)`)
alongside `conjd_e2_eq_1_even` in `Paper2/LaurentCoalescing.lean`:
  - Section 1: Odd bordered matrix `N_{N, L}` (`oddBorderedMat`), polynomial-clearing bridge,
    and Step-1 reduction `biform_nondeg_of_oddBordered_det_ne_zero`.
  - Section 2: Odd generalized bordered matrix `M(V, r, L; S₁..S_k | S_μ)` (`oddGenBorderedMat`),
    Step-1 coalescing (`ε⁻⁴` pole), multi-step coalescing (`ε⁻²` pole), and `w_r → ∞` limit (`det K`).
  - Section 3: Lemma 5 (`det_Kmat_ne_zero` by induction on `t ≥ 1`).
  - Section 4: Lemma 2b (`extract_odd_partition` for all `t ≥ 2`).
  - Section 5: End-to-end assembly `conjd_e2_eq_1_odd` for all `t ≥ 2` (`N = 9, 11, 13, ...`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import LaurentCoalescing

open scoped BigOperators Matrix
open Polynomial

namespace Harborth.Paper2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Section 1: Odd Bordered Matrix `oddBorderedMat` & Step-1 Reduction -/

section OddBordered

/-- `B^{(3)}` restricted to `Fin (d + 1)` (`e₂ = 1`). -/
noncomputable def box1 {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (L : Tournament V) (w : V → K) (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun i j =>
    ∑ p : V, ∑ q : V,
      tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
        (w p + w q) ^ 3 * w p ^ i.1 * w q ^ j.1

/-- Linear functional `ψ(X^i) = ∑_{p, q} L_{pq} λ_p λ_q (w_p + w_q)^2 w_p^i`. -/
noncomputable def psiVec {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (L : Tournament V) (w : V → K) (d : ℕ) : Fin (d + 1) → K :=
  fun i =>
    ∑ p : V, ∑ q : V,
      tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
        (w p + w q) ^ 2 * w p ^ i.1

/-- The `(d + 2) × (d + 2)` odd bordered alternating matrix `N_{V, L} = [[B^{(3)}, ψ], [ψᵀ, 0]]`. -/
noncomputable def oddBorderedMat {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (L : Tournament V) (w : V → K) (d : ℕ) :
    Matrix (Fin (d + 1) ⊕ Unit) (Fin (d + 1) ⊕ Unit) K :=
  Matrix.fromBlocks (box1 L w d)
    (Matrix.of fun i _ => psiVec L w d i)
    (Matrix.of fun _ j => psiVec L w d j)
    0

/-- In char 2 with `|V| ≥ 4`, `ψ(1) = psiVec L w d 0 = 0` identically by Lagrange! -/
lemma psiVec_zero_eq_zero {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    (hcard : 4 ≤ Fintype.card V) (L : Tournament V) {w : V → K} (hw : Function.Injective w)
    (d : ℕ) : psiVec L w d 0 = 0 := by
  unfold psiVec
  simp only [Fin.val_zero, pow_zero, mul_one]
  -- Expand `(w p + w q)^2 = w p^2 + w q^2` and pair `(p, q)` with `(q, p)`!
  have hsq : ∀ p q : V,
      tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 2 =
      tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * w p ^ 2 +
      tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * w q ^ 2 := fun p q => by
    rw [char2_add_sq]; ring
  simp_rw [hsq, Finset.sum_add_distrib]
  -- Swap `p, q` in the second double sum!
  have hswap : (∑ p : V, ∑ q : V, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * w q ^ 2) =
      ∑ p : V, ∑ q : V, tourEntry (K := K) (L.adj q p) * lagWt w p * lagWt w q * w p ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hswap, ← Finset.sum_add_distrib]
  have hcomb : (∑ p : V, ((∑ q : V, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * w p ^ 2) +
      (∑ q : V, tourEntry (K := K) (L.adj q p) * lagWt w p * lagWt w q * w p ^ 2))) =
      ∑ p : V, ∑ q : V, (if p = q then (0 : K) else 1) * lagWt w p * lagWt w q * w p ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p = q
    · subst hpq; simp [L.irrefl, tourEntry_zero]
    · have hc : tourEntry (K := K) (L.adj p q) + tourEntry (K := K) (L.adj q p) = 1 := by
        rw [← tourEntry_add, L.complete p q hpq, tourEntry_one]
      rw [if_neg hpq, one_mul]
      calc
        tourEntry (L.adj p q) * lagWt w p * lagWt w q * w p ^ 2 +
            tourEntry (L.adj q p) * lagWt w p * lagWt w q * w p ^ 2
          = (tourEntry (L.adj p q) + tourEntry (L.adj q p)) * (lagWt w p * lagWt w q * w p ^ 2) := by ring
        _ = _ := by rw [hc]; ring
  rw [hcomb]
  have hsplit : ∀ p : V, (∑ q : V, (if p = q then (0 : K) else 1) * lagWt w p * lagWt w q * w p ^ 2) =
      (lagWt w p * w p ^ 2) * (∑ q : V, lagWt w q) + (lagWt w p * w p) ^ 2 := fun p => by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    simp only [↓reduceIte, zero_mul, zero_add]
    have hrest : (∑ q ∈ Finset.univ.erase p, (if p = q then (0 : K) else 1) * lagWt w p * lagWt w q * w p ^ 2) =
        ∑ q ∈ Finset.univ.erase p, lagWt w p * w p ^ 2 * lagWt w q :=
      Finset.sum_congr rfl fun q hq => by rw [if_neg (Finset.ne_of_mem_erase hq).symm]; ring
    rw [hrest, add_comm ((lagWt w p * w p ^ 2) * lagWt w p), add_assoc]
    have hdiag : lagWt w p * w p ^ 2 * lagWt w p + (lagWt w p * w p) ^ 2 = 0 := by
      have : lagWt w p * w p ^ 2 * lagWt w p = (lagWt w p * w p) ^ 2 := by ring
      rw [this, char2_add_self]
    rw [hdiag, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h0 : (∑ q : V, lagWt w q) = 0 := by
    simpa using lagWt_sum_pow_zero hw (by omega : 0 + 1 < Fintype.card V)
  have h1 : (∑ p : V, lagWt w p * w p) = 0 := by
    simpa using lagWt_sum_pow_zero hw (by omega : 1 + 1 < Fintype.card V)
  have hsq_sum : (∑ p : V, (lagWt w p * w p) ^ 2) = (∑ p : V, lagWt w p * w p) ^ 2 := by
    classical
    have hchar2_sum : ∀ (s : Finset V) (f : V → K), (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, char2_add_sq, ih]
    exact (hchar2_sum Finset.univ (fun p => lagWt w p * w p)).symm
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, hsq_sum, h1, zero_pow (by decide : 2 ≠ 0)]

/-- In char 2 with `|V| ≥ 4`, `ψ` with `w_q^j` equals `ψ` with `w_p^j`! -/
lemma psiVec_eq_wq {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    (hcard : 4 ≤ Fintype.card V) (L : Tournament V) {w : V → K} (hw : Function.Injective w)
    (d : ℕ) (i : Fin (d + 1)) :
    (∑ p : V, ∑ q : V, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
        (w p + w q) ^ 2 * w q ^ i.1) = psiVec L w d i := by
  -- Show their sum is `0` in char 2!
  have hsum0 : (∑ p : V, ∑ q : V, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
        (w p + w q) ^ 2 * w q ^ i.1) + psiVec L w d i = 0 := by
    unfold psiVec
    have hswap : (∑ p : V, ∑ q : V, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
          (w p + w q) ^ 2 * w q ^ i.1) =
        ∑ p : V, ∑ q : V, tourEntry (K := K) (L.adj q p) * lagWt w p * lagWt w q *
          (w p + w q) ^ 2 * w p ^ i.1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hswap, ← Finset.sum_add_distrib]
    have hcomb : (∑ p : V, ((∑ q : V, tourEntry (K := K) (L.adj q p) * lagWt w p * lagWt w q * (w p + w q) ^ 2 * w p ^ i.1) +
        (∑ q : V, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 2 * w p ^ i.1))) =
        ∑ p : V, ∑ q : V, lagWt w p * lagWt w q * (w p ^ 2 + w q ^ 2) * w p ^ i.1 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p = q
      · subst hpq; simp [L.irrefl, tourEntry_zero, char2_add_self]
      · have hc : tourEntry (K := K) (L.adj q p) + tourEntry (K := K) (L.adj p q) = 1 := by
          rw [← tourEntry_add, add_comm, L.complete p q hpq, tourEntry_one]
        rw [char2_add_sq]
        calc
          tourEntry (L.adj q p) * lagWt w p * lagWt w q * (w p ^ 2 + w q ^ 2) * w p ^ i.1 +
              tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p ^ 2 + w q ^ 2) * w p ^ i.1
            = (tourEntry (L.adj q p) + tourEntry (L.adj p q)) *
                (lagWt w p * lagWt w q * (w p ^ 2 + w q ^ 2) * w p ^ i.1) := by ring
          _ = _ := by rw [hc]; ring
    rw [hcomb]
    have h0 : (∑ q : V, lagWt w q) = 0 := by
      simpa using lagWt_sum_pow_zero hw (by omega : 0 + 1 < Fintype.card V)
    have h2 : (∑ q : V, lagWt w q * w q ^ 2) = 0 := lagWt_sum_pow_zero hw (by omega : 2 + 1 < Fintype.card V)
    refine Finset.sum_eq_zero fun p _ => ?_
    calc
      (∑ q : V, lagWt w p * lagWt w q * (w p ^ 2 + w q ^ 2) * w p ^ i.1)
        = (lagWt w p * w p ^ 2 * w p ^ i.1) * (∑ q : V, lagWt w q) +
          (lagWt w p * w p ^ i.1) * (∑ q : V, lagWt w q * w q ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => by ring
      _ = 0 := by rw [h0, h2, mul_zero, mul_zero, add_zero]
  rw [← add_zero (psiVec L w d i), ← hsum0]
  rw [add_comm _ (psiVec L w d i), ← add_assoc, char2_add_self, zero_add]

/-- Polynomial matrix clearing `Δ_all^2` denominators of `oddBorderedMat` over `MvPolynomial (Fin N) (ZMod 2)`. -/
noncomputable def oddBorderedPolyMat {N : ℕ} (L : Tournament (Fin N)) (d : ℕ) :
    Matrix (Fin (d + 1) ⊕ Unit) (Fin (d + 1) ⊕ Unit) (MvPolynomial (Fin N) (ZMod 2)) :=
  Matrix.fromBlocks
    (Matrix.of fun i j =>
      ∑ p : Fin N, ∑ q : Fin N,
        MvPolynomial.C (L.adj p q) * deltaComplPoly N (ZMod 2) p * deltaComplPoly N (ZMod 2) q *
          (MvPolynomial.X p - MvPolynomial.X q) ^ 3 * MvPolynomial.X p ^ i.1 * MvPolynomial.X q ^ j.1)
    (Matrix.of fun i _ =>
      ∑ p : Fin N, ∑ q : Fin N,
        MvPolynomial.C (L.adj p q) * deltaComplPoly N (ZMod 2) p * deltaComplPoly N (ZMod 2) q *
          (MvPolynomial.X p - MvPolynomial.X q) ^ 2 * MvPolynomial.X p ^ i.1)
    (Matrix.of fun _ j =>
      ∑ p : Fin N, ∑ q : Fin N,
        MvPolynomial.C (L.adj p q) * deltaComplPoly N (ZMod 2) p * deltaComplPoly N (ZMod 2) q *
          (MvPolynomial.X p - MvPolynomial.X q) ^ 2 * MvPolynomial.X p ^ j.1)
    0

/-- Specialization of `oddBorderedPolyMat` to any char-2 field `(K, w)` yields `(Δ_all)^2 • oddBorderedMat`. -/
lemma oddBorderedPolyMat_eval₂ {N d : ℕ} {K : Type*} [Field K] [CharP K 2]
    (f : ZMod 2 →+* K) (L : Tournament (Fin N)) {w : Fin N → K} (hw : Function.Injective w) :
    (oddBorderedPolyMat L d).map (MvPolynomial.eval₂ f w) =
      (MvPolynomial.eval₂ f w (deltaAllPoly N (ZMod 2)) ^ 2) • oddBorderedMat L w d := by
  have hte : ∀ b : ZMod 2, MvPolynomial.eval₂ f w (MvPolynomial.C b) = tourEntry (K := K) b := fun b => by
    rw [MvPolynomial.eval₂_C]
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz2 b with rfl | rfl <;> simp [tourEntry]
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [Matrix.map_apply, oddBorderedPolyMat, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, oddBorderedMat, box1, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
        hte, eval₂_deltaCompl_eq f hw, lagWt_eq_lagrangeWeight]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [char2_sub_eq_add]; ring
    | inr _ =>
      simp only [Matrix.map_apply, oddBorderedPolyMat, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, oddBorderedMat, psiVec, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
        hte, eval₂_deltaCompl_eq f hw, lagWt_eq_lagrangeWeight]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [char2_sub_eq_add]; ring
  | inr _ =>
    cases y with
    | inl j =>
      simp only [Matrix.map_apply, oddBorderedPolyMat, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, oddBorderedMat, psiVec, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
        hte, eval₂_deltaCompl_eq f hw, lagWt_eq_lagrangeWeight]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [char2_sub_eq_add]; ring
    | inr _ =>
      simp [oddBorderedPolyMat, oddBorderedMat]

/-- Any char-2 witness `(K, w)` for `oddBorderedMat` lifts to `GenField N (ZMod 2)`! -/
theorem oddBordered_gen_of_char2_witness {N d : ℕ} (L : Tournament (Fin N))
    (h : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : Fin N → K),
      Function.Injective w ∧ (oddBorderedMat L w d).det ≠ 0) :
    (oddBorderedMat L (genNodes N (ZMod 2)) d).det ≠ 0 := by
  rcases h with ⟨K, _, _, w, hw, hdetK⟩
  let f2 : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have hP2_ne : (oddBorderedPolyMat L d).det ≠ 0 := by
    apply zmod2_poly_ne_zero_of_eval_ne_zero _ w
    have hmap := congrArg Matrix.det (oddBorderedPolyMat_eval₂ (d := d) f2 L hw)
    change ((oddBorderedPolyMat L d).map (MvPolynomial.eval₂Hom f2 w)).det = _ at hmap
    rw [map_det_eq, Matrix.det_smul] at hmap
    change MvPolynomial.eval₂Hom f2 w (oddBorderedPolyMat L d).det ≠ 0
    rw [hmap]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 (eval₂_deltaAllPoly_ne_zero f2 hw))) hdetK
  have : CharP (GenField N (ZMod 2)) 2 := charP_genField_zmod2 N
  have hmap := congrArg Matrix.det
    (oddBorderedPolyMat_eval₂ (d := d) (genBaseHom N (ZMod 2)) L (genNodes_injective N (ZMod 2)))
  rw [eval₂_genNodes_eq_algebraMap (ZMod 2), map_det_eq, Matrix.det_smul] at hmap
  intro h0
  rw [h0, mul_zero] at hmap
  exact hP2_ne (IsFractionRing.injective _ _ (hmap.trans (map_zero _).symm))

/-- **Step-1 Reduction for Odd `N`, `e₂ = 1` (`biform_nondeg_of_oddBordered_det_ne_zero`):**
If `e₁ ≥ 1`, `e₁ + 4 = N`, and `(oddBorderedMat L (genNodes N (ZMod 2)) (e₁ - 1)).det ≠ 0`,
then `biformMat L` on `P_{e₁, 1}` is non-degenerate over BOTH `𝔽₂(w)` AND `ℚ(w)`! -/
theorem biform_nondeg_of_oddBordered_det_ne_zero {N e₁ : ℕ} (h1 : 1 ≤ e₁) (hN : e₁ + 4 = N)
    (L : Tournament (Fin N))
    (hodd : (oddBorderedMat L (genNodes N (ZMod 2)) (e₁ - 1)).det ≠ 0) :
    (biformMat L (genNodes N (ZMod 2)) e₁ 1).det ≠ 0 ∧
    (biformMat L (genNodes N ℚ) e₁ 1).det ≠ 0 := by
  let K := GenField N (ZMod 2)
  have : CharP K 2 := charP_genField_zmod2 N
  let w := genNodes N (ZMod 2)
  have hw : Function.Injective w := genNodes_injective N (ZMod 2)
  have hdet2 : (biformMat L w e₁ 1).det ≠ 0 := by
    by_contra hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨f, hfne, hf0⟩
    have hdiag := biform_diag_zero_of_ker (by omega : e₁ + 1 + 3 = N) L f hf0
    rcases (bivar_factor_diag (by omega) hw f hdiag).2 h1 (le_refl 1) with ⟨h, hfac, hh0_imp⟩
    let h' : Fin ((e₁ - 1) + 1) → K := fun a => h (⟨a.1, by omega⟩, 0)
    have hfac' : ∀ x y : K, evalBivar f x y = (x - y) * (∑ a : Fin ((e₁ - 1) + 1), h' a * x ^ a.1) := fun x y => by
      rw [hfac x y]; congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_bij (fun a _ => ⟨a.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => by simpa [Fin.ext_iff] using heq)
        (fun a _ => ⟨⟨a.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun a _ => by
          rw [Fin.sum_univ_one]
          simp [h'])
    -- Show `oddBorderedMat *ᵥ (Sum.elim h' 0) = 0`!
    have hv0 : (oddBorderedMat L w (e₁ - 1)).mulVec (Sum.elim h' (fun _ => 0)) = 0 := by
      funext row
      cases row with
      | inl c =>
        -- Test `g = (X - Y) * X^c`!
        let g : Fin (e₁ + 1) × Fin (1 + 1) → K := fun ab =>
          (if ab.1.1 = c.1 + 1 ∧ ab.2.1 = 0 then (1 : K) else 0) -
          (if ab.1.1 = c.1 ∧ ab.2.1 = 1 then (1 : K) else 0)
        have hg_eval : ∀ x y : K, evalBivar g x y = (x - y) * x ^ c.1 := fun x y => by
          unfold evalBivar
          simp_rw [g, sub_mul, Finset.sum_sub_distrib]
          have hs1 : (∑ ab : Fin (e₁ + 1) × Fin 2,
              (if ab.1.1 = c.1 + 1 ∧ ab.2.1 = 0 then (1 : K) else 0) * x ^ ab.1.1 * y ^ ab.2.1) =
              x ^ (c.1 + 1) := by
            let t1 : Fin (e₁ + 1) × Fin 2 := (⟨c.1 + 1, by omega⟩, 0)
            rw [Finset.sum_eq_single t1]
            · simp only [t1, Fin.val_zero, and_self, ↓reduceIte, one_mul, pow_zero, mul_one]
            · intro ab _ hne
              have hcond : ¬ (ab.1.1 = c.1 + 1 ∧ ab.2.1 = 0) := fun ⟨h1', h2'⟩ =>
                hne (Prod.ext (Fin.ext h1') (Fin.ext h2'))
              simp only [if_neg hcond, zero_mul]
            · intro h; exact absurd (Finset.mem_univ t1) h
          have hs2 : (∑ ab : Fin (e₁ + 1) × Fin 2,
              (if ab.1.1 = c.1 ∧ ab.2.1 = 1 then (1 : K) else 0) * x ^ ab.1.1 * y ^ ab.2.1) =
              x ^ c.1 * y := by
            let t2 : Fin (e₁ + 1) × Fin 2 := (⟨c.1, by omega⟩, 1)
            rw [Finset.sum_eq_single t2]
            · simp only [t2, Fin.val_one, and_self, ↓reduceIte, one_mul, pow_one]
            · intro ab _ hne
              have hcond : ¬ (ab.1.1 = c.1 ∧ ab.2.1 = 1) := fun ⟨h1', h2'⟩ =>
                hne (Prod.ext (Fin.ext h1') (Fin.ext h2'))
              simp only [if_neg hcond, zero_mul]
            · intro h; exact absurd (Finset.mem_univ t2) h
          rw [hs1, hs2, pow_succ]; ring
        have hdot0 : dotProduct g ((biformMat L w e₁ 1).mulVec f) = 0 := by rw [hf0, dotProduct_zero]
        rw [biformMat_quad] at hdot0
        change ∑ x : Fin ((e₁ - 1) + 1) ⊕ Unit, oddBorderedMat L w (e₁ - 1) (Sum.inl c) x * Sum.elim h' (fun _ => 0) x = 0
        rw [Fintype.sum_sum_type]
        simp only [oddBorderedMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Sum.elim_inl,
          Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, box1, Matrix.of_apply]
        calc
          (∑ j : Fin ((e₁ - 1) + 1),
              (∑ p : Fin N, ∑ q : Fin N, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ c.1 * w q ^ j.1) * h' j)
            = ∑ p : Fin N, ∑ q : Fin N, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ c.1 * (∑ j : Fin ((e₁ - 1) + 1), h' j * w q ^ j.1) := by
                have h1 : ∀ j : Fin ((e₁ - 1) + 1),
                    (∑ p : Fin N, ∑ q : Fin N, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
                      (w p + w q) ^ 3 * w p ^ c.1 * w q ^ j.1) * h' j =
                    ∑ p : Fin N, ∑ q : Fin N, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
                      (w p + w q) ^ 3 * w p ^ c.1 * w q ^ j.1 * h' j := fun j => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => Finset.sum_mul _ _ _
                simp_rw [h1]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ p : Fin N, ∑ q : Fin N, tourEntry (K := K) (L.adj p q) *
                Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
                (w p - w q) * evalBivar g (w p) (w q) * evalBivar f (w q) (w p) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                rw [hg_eval, hfac', lagWt_eq_lagrangeWeight, lagWt_eq_lagrangeWeight,
                  char2_sub_eq_add (w p) (w q), char2_sub_eq_add (w q) (w p)]
                ring
          _ = 0 := hdot0
      | inr _ =>
        -- Test `g = 1` (`Pi.single (0, 0) 1`)!
        let g : Fin (e₁ + 1) × Fin (1 + 1) → K := Pi.single (0, 0) 1
        have hg_eval : ∀ x y : K, evalBivar g x y = 1 := fun x y => by
          unfold evalBivar; rw [Finset.sum_eq_single (0, 0)]
          · simp [g]
          · intro ab _ hne; simp [g, Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdot0 : dotProduct g ((biformMat L w e₁ 1).mulVec f) = 0 := by rw [hf0, dotProduct_zero]
        rw [biformMat_quad] at hdot0
        change ∑ x : Fin ((e₁ - 1) + 1) ⊕ Unit, oddBorderedMat L w (e₁ - 1) (Sum.inr ()) x * Sum.elim h' (fun _ => 0) x = 0
        rw [Fintype.sum_sum_type]
        simp only [oddBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
        calc
          (∑ j : Fin ((e₁ - 1) + 1), psiVec L w (e₁ - 1) j * h' j)
            = ∑ j : Fin ((e₁ - 1) + 1),
                (∑ p : Fin N, ∑ q : Fin N, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
                  (w p + w q) ^ 2 * w q ^ j.1) * h' j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [psiVec_eq_wq (by rw [Fintype.card_fin]; omega) L hw]
          _ = ∑ p : Fin N, ∑ q : Fin N, tourEntry (K := K) (L.adj p q) *
                Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
                (w p - w q) * evalBivar g (w p) (w q) * evalBivar f (w q) (w p) := by
                have h1 : ∀ j : Fin ((e₁ - 1) + 1),
                    (∑ p : Fin N, ∑ q : Fin N, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
                      (w p + w q) ^ 2 * w q ^ j.1) * h' j =
                    ∑ p : Fin N, ∑ q : Fin N, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
                      (w p + w q) ^ 2 * w q ^ j.1 * h' j := fun j => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => Finset.sum_mul _ _ _
                simp_rw [h1]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [hg_eval, hfac', lagWt_eq_lagrangeWeight, lagWt_eq_lagrangeWeight,
                  char2_sub_eq_add (w p) (w q), char2_sub_eq_add (w q) (w p)]
                rw [mul_one, ← mul_assoc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := hdot0
    have hv_zero : Sum.elim h' (fun _ : Unit => (0 : K)) = 0 := by
      by_contra hne
      exact hodd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨Sum.elim h' (fun _ => 0), hne, hv0⟩)
    have hh_zero : h = 0 := by
      funext ⟨a, b⟩
      have hb0 : b = 0 := Fin.ext (by omega)
      subst hb0
      have := congrFun hv_zero (Sum.inl ⟨a.1, by omega⟩)
      simpa [h'] using this
    exact hfne (hh0_imp hh_zero)
  -- Lift `hdet2` to `ℚ(w)` identically to `biform_nondeg_of_b3_det_ne_zero`!
  have hP2_ne : (biformPolyMat (ZMod 2) L e₁ 1).det ≠ 0 := by
    have hmap := congrArg Matrix.det (biformPolyMat_eval₂ (genBaseHom N (ZMod 2)) L hw e₁ 1)
    rw [eval₂_genNodes_eq_algebraMap (ZMod 2), map_det_eq, Matrix.det_smul] at hmap
    intro h0; rw [h0, map_zero] at hmap
    have hDne : (MvPolynomial.eval₂ (genBaseHom N (ZMod 2)) w (deltaAllPoly N (ZMod 2)) ^ 2) ^
        Fintype.card (Fin (e₁ + 1) × Fin (1 + 1)) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero 2 (eval₂_deltaAllPoly_ne_zero _ hw))
    rw [eval₂_genNodes_eq_algebraMap (ZMod 2)] at hDne
    exact mul_ne_zero hDne hdet2 hmap.symm
  have hdetQ : (biformMat L (genNodes N ℚ) e₁ 1).det ≠ 0 := by
    have hmod2 : MvPolynomial.map (Int.castRingHom (ZMod 2)) (biformPolyMat ℤ L e₁ 1).det =
        (biformPolyMat (ZMod 2) L e₁ 1).det := by
      rw [← map_det_eq]; congr 1; ext ab cd
      simp only [Matrix.map_apply, biformPolyMat, Matrix.of_apply, map_sum, map_mul, map_sub, map_pow,
        MvPolynomial.map_X, tourEntry_map, map_deltaComplPoly]
    have hQ_poly := rat_gen_ne_zero_of_zmod2_poly_ne_zero (biformPolyMat ℤ L e₁ 1).det (by rw [hmod2]; exact hP2_ne)
    have hQ_mat : MvPolynomial.map (Int.castRingHom ℚ) (biformPolyMat ℤ L e₁ 1).det =
        (biformPolyMat ℚ L e₁ 1).det := by
      rw [← map_det_eq]; congr 1; ext ab cd
      simp only [Matrix.map_apply, biformPolyMat, Matrix.of_apply, map_sum, map_mul, map_sub, map_pow,
        MvPolynomial.map_X, tourEntry_map, map_deltaComplPoly]
    rw [hQ_mat] at hQ_poly
    have hmap := congrArg Matrix.det
      (biformPolyMat_eval₂ (genBaseHom N ℚ) L (genNodes_injective N ℚ) e₁ 1)
    rw [eval₂_genNodes_eq_algebraMap ℚ, map_det_eq, Matrix.det_smul] at hmap
    intro h0; rw [h0, mul_zero] at hmap
    exact hQ_poly hmap
  exact ⟨hdet2, hdetQ⟩

end OddBordered

/-! ### Section 2: Odd Generalized Bordered Matrix `oddGenBorderedMat`, Coalescing, & `w_r → ∞` -/

section OddCoalescing

/-- Border block for `oddGenBorderedMat`: `k` standard `ℓ`-borders + `1` `μ`-border, all anchored at `r`. -/
noncomputable def oddBorderBlock {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (w : V → K) (d k : ℕ) (r : V) (ind : Fin k → V → ZMod 2) (indMu : V → ZMod 2) :
    Matrix (Fin (d + 1)) (Fin k ⊕ Unit) K :=
  Matrix.of fun i col =>
    match col with
    | Sum.inl c => ∑ q : V, tourEntry (K := K) (ind c q) * lagWt w q * (w q + w r) ^ 3 * w q ^ i.1
    | Sum.inr _ => ∑ q : V, tourEntry (K := K) (indMu q) * lagWt w q * (w q + w r) ^ 2 * w q ^ i.1

/-- Odd generalized bordered matrix `M(V, r, L; S₁..S_k | S_μ)` (zero corner, all borders anchored at `r`). -/
noncomputable def oddGenBorderedMat {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (L : Tournament V) (w : V → K) (d k : ℕ) (r : V)
    (ind : Fin k → V → ZMod 2) (indMu : V → ZMod 2) :
    Matrix (Fin (d + 1) ⊕ (Fin k ⊕ Unit)) (Fin (d + 1) ⊕ (Fin k ⊕ Unit)) K :=
  Matrix.fromBlocks (box1 L w d) (oddBorderBlock w d k r ind indMu)
    (oddBorderBlock w d k r ind indMu)ᵀ 0

/-- **Lemma 3 (Odd Step 1 Coalescing, pole `ε⁻⁴`):**
Coalescing `a → r` on `oddBorderedMat` (`|V| ≥ 4`, `d ≥ 1`) reduces nonsingularity to
`oddGenBorderedMat` on `V' = {v : V // v ≠ a}` with `k = 1`, `ind 0 = indMu = S_{ar}`! -/
theorem oddBordered_step1_coalesce {V K : Type} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    (hcard : 4 ≤ Fintype.card V) (L : Tournament V) {a r : V} (har : a ≠ r)
    {d : ℕ} (hd : 1 ≤ d)
    (w0 : {v : V // v ≠ a} → K) (hw0 : Function.Injective w0)
    (hdet0 :
      let V' := {v : V // v ≠ a}
      let r' : V' := ⟨r, har.symm⟩
      let L' := inducedTournament L (fun v => v ≠ a)
      let Sar : V' → ZMod 2 := fun q => if q = r' then 0 else L.adj q.1 a + L.adj q.1 r
      (oddGenBorderedMat L' w0 (d - 1) 1 r' (fun _ => Sar) Sar).det ≠ 0) :
    ∃ w : V → RatFunc K, Function.Injective w ∧ (oddBorderedMat L w d).det ≠ 0 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let V' := {v : V // v ≠ a}
  let r' : V' := ⟨r, har.symm⟩
  let u : K := w0 r'
  let C : K := lagWt w0 r'
  have hCne : C ≠ 0 := lagWt_ne_zero hw0 r'
  let L' := inducedTournament L (fun v => v ≠ a)
  let Sar : V' → ZMod 2 := fun q => if q = r' then 0 else L.adj q.1 a + L.adj q.1 r
  let w : V → RatFunc K := coalNodes har w0
  let wR : V → Reg0 K := coalNodesReg0 har w0
  have hw_inj : Function.Injective w := coalNodes_injective har hw0
  refine ⟨w, hw_inj, ?_⟩
  let Idx := Fin (d' + 2) ⊕ Unit
  let Idx' := Fin (d' + 1) ⊕ (Fin 1 ⊕ Unit)
  let eIdx : Idx' ≃ Idx :=
    { toFun := fun
        | Sum.inl i' => Sum.inl i'.succ
        | Sum.inr (Sum.inl _) => Sum.inl 0
        | Sum.inr (Sum.inr ()) => Sum.inr ()
      invFun := fun
        | Sum.inl i => Fin.cases (Sum.inr (Sum.inl 0)) (fun i' => Sum.inl i') i
        | Sum.inr () => Sum.inr (Sum.inr ())
      left_inv := fun
        | Sum.inl _ => by simp
        | Sum.inr (Sum.inl c) => by have : c = 0 := Fin.ext (by omega); subst this; simp
        | Sum.inr (Sum.inr ()) => rfl
      right_inv := fun
        | Sum.inl i => by refine Fin.cases ?_ ?_ i <;> simp
        | Sum.inr () => rfl }
  let M : Matrix Idx Idx (RatFunc K) := oddBorderedMat L w (d' + 1)
  let P : Matrix Idx' Idx (RatFunc K) := Matrix.of fun x y =>
    match x, y with
    | Sum.inl i', Sum.inl i => if i = i'.succ then 1 else if i = i'.castSucc then (C0 u : RatFunc K) else 0
    | Sum.inr (Sum.inl _), Sum.inl i => if i = 0 then (eps0 (K := K) : RatFunc K) else 0
    | Sum.inr (Sum.inr ()), Sum.inr () => (eps0 (K := K) : RatFunc K)
    | _, _ => 0
  have hP_mul : ∀ {α : Type} [Fintype α] (N : Matrix Idx α (RatFunc K)) (x : Idx') (y : α),
      (P * N) x y = match x with
        | Sum.inl i' => N (Sum.inl i'.succ) y + (C0 u : RatFunc K) * N (Sum.inl i'.castSucc) y
        | Sum.inr (Sum.inl _) => (eps0 (K := K) : RatFunc K) * N (Sum.inl 0) y
        | Sum.inr (Sum.inr ()) => (eps0 (K := K) : RatFunc K) * N (Sum.inr ()) y := by
    intro α _ N x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases x with
    | inl i' =>
      have hs2 : (∑ z : Unit, P (Sum.inl i') (Sum.inr z) * N (Sum.inr z) y) = 0 := by simp [P]
      rw [hs2, add_zero]
      have hpair : ∀ i : Fin (d' + 2),
          P (Sum.inl i') (Sum.inl i) * N (Sum.inl i) y =
            (if i = i'.succ then N (Sum.inl i'.succ) y else 0) +
            (if i = i'.castSucc then (C0 u : RatFunc K) * N (Sum.inl i'.castSucc) y else 0) := fun i => by
        have hne : i'.succ ≠ i'.castSucc := fun h => by have := congrArg Fin.val h; simp at this
        simp only [P, Matrix.of_apply]
        by_cases h1 : i = i'.succ
        · subst h1; simp [hne]
        · by_cases h2 : i = i'.castSucc
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    | inr s =>
      cases s with
      | inl c =>
        have hs2 : (∑ z : Unit, P (Sum.inr (Sum.inl c)) (Sum.inr z) * N (Sum.inr z) y) = 0 := by simp [P]
        rw [hs2, add_zero, Finset.sum_eq_single (0 : Fin (d' + 2))]
        · simp [P]
        · intro i _ hne; simp [P, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | inr _ =>
        have hs1 : (∑ i : Fin (d' + 2), P (Sum.inr (Sum.inr ())) (Sum.inl i) * N (Sum.inl i) y) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [P]
        rw [hs1, zero_add]; simp [P]
  have hPMP : ∀ x y : Idx',
      (P * M * Pᵀ) x y = match x, y with
        | Sum.inl i', Sum.inl j' =>
            ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
              (w p + w q) ^ 3 * (w p + C0 u) * (w q + C0 u) * w p ^ i'.1 * w q ^ j'.1
        | Sum.inl i', Sum.inr (Sum.inl _) =>
            (eps0 (K := K) : RatFunc K) * ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) *
              lagWt w p * lagWt w q * (w p + w q) ^ 3 * (w p + C0 u) * w p ^ i'.1
        | Sum.inr (Sum.inl _), Sum.inl j' =>
            (eps0 (K := K) : RatFunc K) * ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) *
              lagWt w p * lagWt w q * (w p + w q) ^ 3 * (w q + C0 u) * w q ^ j'.1
        | Sum.inl i', Sum.inr (Sum.inr ()) =>
            (eps0 (K := K) : RatFunc K) * ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) *
              lagWt w p * lagWt w q * (w p + w q) ^ 2 * (w p + C0 u) * w p ^ i'.1
        | Sum.inr (Sum.inr ()), Sum.inl j' =>
            (eps0 (K := K) : RatFunc K) * ∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) *
              lagWt w p * lagWt w q * (w p + w q) ^ 2 * (w p + C0 u) * w p ^ j'.1
        | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) =>
            (eps0 (K := K) : RatFunc K) ^ 2 * box1 L w (d' + 1) 0 0
        | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => 0
        | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => 0 := by
    intro x y
    have hR : ∀ (N : Matrix Idx' Idx (RatFunc K)) (a b : Idx'),
        (N * Pᵀ) a b = match b with
          | Sum.inl j' => N a (Sum.inl j'.succ) + (C0 u : RatFunc K) * N a (Sum.inl j'.castSucc)
          | Sum.inr (Sum.inl _) => (eps0 (K := K) : RatFunc K) * N a (Sum.inl 0)
          | Sum.inr (Sum.inr ()) => (eps0 (K := K) : RatFunc K) * N a (Sum.inr ()) := fun N a b => by
      have hT : (P * Nᵀ) b a = (N * Pᵀ) a b := by
        rw [← Matrix.transpose_apply (N * Pᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← hT, hP_mul Nᵀ b a]; cases b <;> rfl
    rw [hR (P * M) x y]
    have hpsi0 : psiVec L w (d' + 1) 0 = 0 := psiVec_zero_eq_zero hcard L hw_inj (d' + 1)
    cases x with
    | inl i' =>
      cases y with
      | inl j' =>
        dsimp only; rw [hP_mul M, hP_mul M]
        simp only [M, oddBorderedMat, Matrix.fromBlocks_apply₁₁, box1, Matrix.of_apply,
          Fin.val_succ, Fin.val_castSucc]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [pow_succ, pow_succ]; ring
      | inr sy =>
        cases sy with
        | inl c =>
          dsimp only; rw [hP_mul M]
          simp only [M, oddBorderedMat, Matrix.fromBlocks_apply₁₁, box1, Matrix.of_apply,
            Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.val_castSucc]
          congr 1; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by rw [pow_succ]; ring
        | inr _ =>
          dsimp only; rw [hP_mul M]
          simp only [M, oddBorderedMat, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, psiVec,
            Fin.val_succ, Fin.val_castSucc]
          congr 1; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by rw [pow_succ]; ring
    | inr sx =>
      cases sx with
      | inl cx =>
        cases y with
        | inl j' =>
          dsimp only; rw [hP_mul M, hP_mul M]
          simp only [M, oddBorderedMat, Matrix.fromBlocks_apply₁₁, box1, Matrix.of_apply,
            Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.val_castSucc]
          rw [← mul_assoc, mul_comm (C0 u : RatFunc K), mul_assoc, ← mul_add]; congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by rw [pow_succ]; ring
        | inr sy =>
          cases sy with
          | inl cy =>
            dsimp only; rw [hP_mul M]
            simp only [M, oddBorderedMat, Matrix.fromBlocks_apply₁₁]; ring
          | inr _ =>
            dsimp only; rw [hP_mul M]
            simp only [M, oddBorderedMat, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hpsi0, mul_zero]
      | inr _ =>
        cases y with
        | inl j' =>
          dsimp only; rw [hP_mul M, hP_mul M]
          simp only [M, oddBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, psiVec,
            Fin.val_succ, Fin.val_castSucc]
          rw [← mul_assoc, mul_comm (C0 u : RatFunc K), mul_assoc, ← mul_add]; congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by rw [pow_succ]; ring
        | inr sy =>
          cases sy with
          | inl cy =>
            dsimp only; rw [hP_mul M]
            simp only [M, oddBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, hpsi0, mul_zero]
          | inr _ =>
            dsimp only; rw [hP_mul M]
            simp only [M, oddBorderedMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero]
  -- Helper: `∑ v : V, g v = g a + ∑ v' : V', g v'.1`!
  have hsplit_a : ∀ {α : Type} [AddCommMonoid α] (g : V → α),
      (∑ v : V, g v) = g a + ∑ v' : V', g v'.1 := fun g => sum_split_a a g
  have hsplit_r' : ∀ {α : Type} [AddCommMonoid α] (g : V' → α),
      (∑ v' : V', g v') = g r' + ∑ v' ∈ (Finset.univ : Finset V').erase r', g v' :=
    fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ r')).symm
  have hteC : ∀ b : ZMod 2, (C0 (tourEntry (K := K) b) : RatFunc K) = tourEntry (K := RatFunc K) b :=
    fun b => by rw [C0_val, tourEntry_map]
  have hwa_u : w a + (C0 u : RatFunc K) = 0 := by
    simp only [w, coalNodes, coalNodesReg0_a, u]; exact char2_add_self _
  have hwr_u : w r + (C0 u : RatFunc K) = (eps0 (K := K) : RatFunc K) := by
    simp only [w, coalNodes, coalNodesReg0_r, u, Subring.coe_add]
    rw [add_comm (C0 (w0 r') : RatFunc K), add_assoc, char2_add_self, add_zero]
  have hwr_a : w r + w a = (eps0 (K := K) : RatFunc K) := by
    simp only [w, coalNodes, coalNodesReg0_r, coalNodesReg0_a, Subring.coe_add]
    rw [add_comm (C0 (w0 r') : RatFunc K), add_assoc, char2_add_self, add_zero]
  -- Build the `Reg0 K` entries for each of the 4 non-zero block types!
  -- 1. Box `(i', j')`: `(w p + u) * lagWt w p = shiftedLagReg0 p` (`p = a` vanishes!), eval0 = `box1 L' w0 d'`!
  let boxReg : Fin (d' + 1) → Fin (d' + 1) → Reg0 K := fun i' j' =>
    ∑ p : V', ∑ q : V', C0 (tourEntry (K := K) (L'.adj p q)) *
      shiftedLagReg0 har hw0 p * shiftedLagReg0 har hw0 q *
      (wR p.1 + wR q.1) ^ 3 * wR p.1 ^ i'.1 * wR q.1 ^ j'.1
  have hbox_val : ∀ i' j', (boxReg i' j' : RatFunc K) = (P * M * Pᵀ) (Sum.inl i') (Sum.inl j') := fun i' j' => by
    rw [hPMP]; dsimp only
    rw [hsplit_a]
    have ha1 : (∑ q : V, tourEntry (K := RatFunc K) (L.adj a q) * lagWt w a * lagWt w q *
        (w a + w q) ^ 3 * (w a + C0 u) * (w q + C0 u) * w a ^ i'.1 * w q ^ j'.1) = 0 :=
      Finset.sum_eq_zero fun q _ => by rw [hwa_u]; ring
    rw [ha1, zero_add]
    simp only [boxReg, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow,
      Subring.coe_add, hteC, shiftedLagReg0_val]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsplit_a]
    have ha2 : tourEntry (K := RatFunc K) (L.adj p.1 a) * lagWt w p.1 * lagWt w a *
        (w p.1 + w a) ^ 3 * (w p.1 + C0 u) * (w a + C0 u) * w p.1 ^ i'.1 * w a ^ j'.1 = 0 := by
      rw [hwa_u]; ring
    rw [ha2, zero_add]
    refine Finset.sum_congr rfl fun q _ => by
      change tourEntry (L.adj p.1 q.1) * ((w p.1 + C0 u) * lagWt w p.1) * ((w q.1 + C0 u) * lagWt w q.1) *
        (w p.1 + w q.1) ^ 3 * w p.1 ^ i'.1 * w q.1 ^ j'.1 = _
      ring
  have hbox_ev : ∀ i' j', eval0 (boxReg i' j') = box1 L' w0 d' i' j' := fun i' j' => by
    simp only [boxReg, box1, Matrix.of_apply, map_sum, map_mul, map_pow, map_add, eval0_C0,
      eval0_shiftedLagReg0, wR, eval0_coalNodesReg0_sub]; rfl
  -- 2. `ℓ`-border `(i', 0)`: `eps * ∑_{p, q} L_{pq} λ_p λ_q (w_p + w_q)^3 (w_p + u) w_p^{i'}` → `C * ℓ_{Sar}`!
  have hwR_val : ∀ v : V, (wR v : RatFunc K) = w v := fun _ => rfl
  let qLagOrZero : V' → Reg0 K := fun q => if hqr : q = r' then 0 else lagOtherReg0 har hw0 q hqr
  let ellReg' : Fin (d' + 1) → Reg0 K := fun i' =>
    (∑ p : V', C0 (tourEntry (K := K) (L.adj p.1 a)) * shiftedLagReg0 har hw0 p * C0 C *
        (wR p.1 + wR a) ^ 3 * wR p.1 ^ i'.1) +
    (∑ p : V', C0 (tourEntry (K := K) (L.adj p.1 r)) * shiftedLagReg0 har hw0 p * epsLagR har hw0 *
        (wR p.1 + wR r) ^ 3 * wR p.1 ^ i'.1) +
    (∑ p : V', ∑ q : V', eps0 * C0 (tourEntry (K := K) (L.adj p.1 q.1)) * shiftedLagReg0 har hw0 p *
        qLagOrZero q * (wR p.1 + wR q.1) ^ 3 * wR p.1 ^ i'.1)
  have hell_val : ∀ i', (ellReg' i' : RatFunc K) = (P * M * Pᵀ) (Sum.inl i') (Sum.inr (Sum.inl 0)) := fun i' => by
    rw [hPMP]; dsimp only
    rw [hsplit_a]
    have ha1 : (∑ q : V, tourEntry (K := RatFunc K) (L.adj a q) * lagWt w a * lagWt w q *
        (w a + w q) ^ 3 * (w a + C0 u) * w a ^ i'.1) = 0 :=
      Finset.sum_eq_zero fun q _ => by rw [hwa_u]; ring
    rw [ha1, zero_add, Finset.mul_sum]
    simp only [ellReg', Subring.coe_add, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
      SubmonoidClass.coe_pow, hteC, shiftedLagReg0_val, epsLagR_val, hwR_val]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsplit_a, hsplit_r', hsplit_r' (fun q : V' => _)]
    have hqr0 : (qLagOrZero r' : RatFunc K) = 0 := by simp [qLagOrZero]
    rw [hqr0, mul_zero, zero_mul, zero_mul, zero_add]
    have hrest : (∑ q ∈ (Finset.univ : Finset V').erase r',
          (eps0 (K := K) : RatFunc K) * tourEntry (L.adj p.1 q.1) * ((w p.1 + C0 u) * lagWt w p.1) *
            (qLagOrZero q : RatFunc K) * (w p.1 + w q.1) ^ 3 * w p.1 ^ i'.1) =
        (eps0 (K := K) : RatFunc K) * ∑ q ∈ (Finset.univ : Finset V').erase r',
          tourEntry (L.adj p.1 q.1) * lagWt w p.1 * lagWt w q.1 * (w p.1 + w q.1) ^ 3 * (w p.1 + C0 u) * w p.1 ^ i'.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hne : q ≠ r' := Finset.ne_of_mem_erase hq
      have hqv : (qLagOrZero q : RatFunc K) = lagWt w q.1 := by
        dsimp only [qLagOrZero]; rw [dif_neg hne, lagOtherReg0_val har hw0 q hne]
      rw [hqv]; ring
    have hC_a : (C0 C : RatFunc K) = (eps0 (K := K) : RatFunc K) * lagWt w a := epsLagA_val har w0
    rw [hrest, hC_a, mul_add (eps0 (K := K) : RatFunc K), mul_add (eps0 (K := K) : RatFunc K)]
    dsimp only [w, u, r']; ring
  have hell_ev : ∀ i', eval0 (ellReg' i') = C * oddBorderBlock w0 d' 1 r' (fun _ => Sar) Sar i' (Sum.inl 0) := fun i' => by
    simp only [ellReg', map_add, map_sum, map_mul, map_pow, eval0_C0, eval0_shiftedLagReg0,
      eval0_epsLagR, eval0_eps0, zero_mul, Finset.sum_const_zero, add_zero, wR, eval0_coalNodesReg0_sub,
      coalNodesReg0_a, coalNodesReg0_r, oddBorderBlock, Matrix.of_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpr : p = r'
    · subst hpr; simp [Sar, r', char2_add_self]
    · simp only [Sar, if_neg hpr, tourEntry_add]
      change tourEntry (L.adj p.1 a) * lagWt w0 p * C * (w0 p + w0 r') ^ 3 * w0 p ^ i'.1 +
          tourEntry (L.adj p.1 r) * lagWt w0 p * C * (w0 p + w0 r') ^ 3 * w0 p ^ i'.1 =
        C * ((tourEntry (L.adj p.1 a) + tourEntry (L.adj p.1 r)) * lagWt w0 p * (w0 p + w0 r') ^ 3 * w0 p ^ i'.1)
      ring
  -- 2b. Transposed `ℓ`-border `(0, j')`: `eps * ∑_{p, q} L_{pq} λ_p λ_q (w_p + w_q)^3 (w_q + u) w_q^{j'}` → `C * ℓ_{Sar}`!
  let ellTReg : Fin (d' + 1) → Reg0 K := fun j' =>
    (∑ q : V', C0 (tourEntry (K := K) (L.adj a q.1)) * C0 C * shiftedLagReg0 har hw0 q *
        (wR a + wR q.1) ^ 3 * wR q.1 ^ j'.1) +
    (∑ q : V', C0 (tourEntry (K := K) (L.adj r q.1)) * epsLagR har hw0 * shiftedLagReg0 har hw0 q *
        (wR r + wR q.1) ^ 3 * wR q.1 ^ j'.1) +
    (∑ p : V', ∑ q : V', eps0 * C0 (tourEntry (K := K) (L.adj p.1 q.1)) * qLagOrZero p *
        shiftedLagReg0 har hw0 q * (wR p.1 + wR q.1) ^ 3 * wR q.1 ^ j'.1)
  have hellT_val : ∀ j', (ellTReg j' : RatFunc K) = (P * M * Pᵀ) (Sum.inr (Sum.inl 0)) (Sum.inl j') := fun j' => by
    rw [hPMP]; dsimp only
    rw [Finset.sum_comm]
    rw [hsplit_a]
    have ha1 : (∑ p : V, tourEntry (K := RatFunc K) (L.adj p a) * lagWt w p * lagWt w a *
        (w p + w a) ^ 3 * (w a + C0 u) * w a ^ j'.1) = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [hwa_u]; ring
    rw [ha1, zero_add, Finset.mul_sum]
    simp only [ellTReg, Subring.coe_add, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
      SubmonoidClass.coe_pow, hteC, shiftedLagReg0_val, epsLagR_val, hwR_val]
    rw [Finset.sum_comm (s := (Finset.univ : Finset V')) (t := (Finset.univ : Finset V')),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hsplit_a, hsplit_r', hsplit_r' (fun p : V' => _)]
    have hpr0 : (qLagOrZero r' : RatFunc K) = 0 := by simp [qLagOrZero]
    rw [hpr0, mul_zero, zero_mul, zero_mul, zero_mul, zero_add]
    have hrest : (∑ p ∈ (Finset.univ : Finset V').erase r',
          (eps0 (K := K) : RatFunc K) * tourEntry (L.adj p.1 q.1) *
            (qLagOrZero p : RatFunc K) *
            ((w q.1 + C0 u) * lagWt w q.1) * (w p.1 + w q.1) ^ 3 * w q.1 ^ j'.1) =
        (eps0 (K := K) : RatFunc K) * ∑ p ∈ (Finset.univ : Finset V').erase r',
          tourEntry (L.adj p.1 q.1) * lagWt w p.1 * lagWt w q.1 * (w p.1 + w q.1) ^ 3 * (w q.1 + C0 u) * w q.1 ^ j'.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ r' := Finset.ne_of_mem_erase hp
      have hpv : (qLagOrZero p : RatFunc K) = lagWt w p.1 := by
        dsimp only [qLagOrZero]; rw [dif_neg hne, lagOtherReg0_val har hw0 p hne]
      rw [hpv]; ring
    have hC_a : (C0 C : RatFunc K) = (eps0 (K := K) : RatFunc K) * lagWt w a := epsLagA_val har w0
    rw [hrest, hC_a, mul_add (eps0 (K := K) : RatFunc K), mul_add (eps0 (K := K) : RatFunc K)]
    dsimp only [w, u, r']; ring
  have hellT_ev : ∀ j', eval0 (ellTReg j') = C * oddBorderBlock w0 d' 1 r' (fun _ => Sar) Sar j' (Sum.inl 0) := fun j' => by
    simp only [ellTReg, map_add, map_sum, map_mul, map_pow, eval0_C0, eval0_shiftedLagReg0,
      eval0_epsLagR, eval0_eps0, zero_mul, Finset.sum_const_zero, add_zero, wR, eval0_coalNodesReg0_sub,
      coalNodesReg0_a, coalNodesReg0_r, oddBorderBlock, Matrix.of_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hqr : q = r'
    · subst hqr; simp [Sar, r', char2_add_self]
    · have hqa : q.1 ≠ a := q.2
      have hqr1 : q.1 ≠ r := fun h => hqr (Subtype.ext h)
      have hflip : L.adj a q.1 + L.adj r q.1 = L.adj q.1 a + L.adj q.1 r := by
        have c1 := L.complete q.1 a hqa
        have c2 := L.complete q.1 r hqr1
        have h2 : ∀ x y z w : ZMod 2, x + y = 1 → z + w = 1 → y + w = x + z := by decide
        exact h2 _ _ _ _ c1 c2
      simp only [Sar, if_neg hqr, ← hflip, tourEntry_add]
      change tourEntry (L.adj a q.1) * C * lagWt w0 q * (w0 r' + w0 q) ^ 3 * w0 q ^ j'.1 +
          tourEntry (L.adj r q.1) * C * lagWt w0 q * (w0 r' + w0 q) ^ 3 * w0 q ^ j'.1 =
        C * ((tourEntry (L.adj a q.1) + tourEntry (L.adj r q.1)) * lagWt w0 q * (w0 q + w0 r') ^ 3 * w0 q ^ j'.1)
      ring
  -- 3. `μ`-border `(i', ())`: `eps * ∑_{p, q} L_{pq} λ_p λ_q (w_p + w_q)^2 (w_p + u) w_p^{i'}` → `C * μ_{Sar}`!
  let muReg : Fin (d' + 1) → Reg0 K := fun i' =>
    (∑ p : V', C0 (tourEntry (K := K) (L.adj p.1 a)) * shiftedLagReg0 har hw0 p * C0 C *
        (wR p.1 + wR a) ^ 2 * wR p.1 ^ i'.1) +
    (∑ p : V', C0 (tourEntry (K := K) (L.adj p.1 r)) * shiftedLagReg0 har hw0 p * epsLagR har hw0 *
        (wR p.1 + wR r) ^ 2 * wR p.1 ^ i'.1) +
    (∑ p : V', ∑ q : V', eps0 * C0 (tourEntry (K := K) (L.adj p.1 q.1)) * shiftedLagReg0 har hw0 p *
        qLagOrZero q * (wR p.1 + wR q.1) ^ 2 * wR p.1 ^ i'.1)
  have hmu_val : ∀ i', (muReg i' : RatFunc K) = (P * M * Pᵀ) (Sum.inl i') (Sum.inr (Sum.inr ())) := fun i' => by
    rw [hPMP]; dsimp only
    rw [hsplit_a]
    have ha1 : (∑ q : V, tourEntry (K := RatFunc K) (L.adj a q) * lagWt w a * lagWt w q *
        (w a + w q) ^ 2 * (w a + C0 u) * w a ^ i'.1) = 0 :=
      Finset.sum_eq_zero fun q _ => by rw [hwa_u]; ring
    rw [ha1, zero_add, Finset.mul_sum]
    simp only [muReg, Subring.coe_add, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
      SubmonoidClass.coe_pow, hteC, shiftedLagReg0_val, epsLagR_val, hwR_val]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsplit_a, hsplit_r', hsplit_r' (fun q : V' => _)]
    have hqr0 : (qLagOrZero r' : RatFunc K) = 0 := by simp [qLagOrZero]
    rw [hqr0, mul_zero, zero_mul, zero_mul, zero_add]
    have hrest : (∑ q ∈ (Finset.univ : Finset V').erase r',
          (eps0 (K := K) : RatFunc K) * tourEntry (L.adj p.1 q.1) * ((w p.1 + C0 u) * lagWt w p.1) *
            (qLagOrZero q : RatFunc K) * (w p.1 + w q.1) ^ 2 * w p.1 ^ i'.1) =
        (eps0 (K := K) : RatFunc K) * ∑ q ∈ (Finset.univ : Finset V').erase r',
          tourEntry (L.adj p.1 q.1) * lagWt w p.1 * lagWt w q.1 * (w p.1 + w q.1) ^ 2 * (w p.1 + C0 u) * w p.1 ^ i'.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hne : q ≠ r' := Finset.ne_of_mem_erase hq
      have hqv : (qLagOrZero q : RatFunc K) = lagWt w q.1 := by
        dsimp only [qLagOrZero]; rw [dif_neg hne, lagOtherReg0_val har hw0 q hne]
      rw [hqv]; ring
    have hC_a : (C0 C : RatFunc K) = (eps0 (K := K) : RatFunc K) * lagWt w a := epsLagA_val har w0
    rw [hrest, hC_a, mul_add (eps0 (K := K) : RatFunc K), mul_add (eps0 (K := K) : RatFunc K)]
    dsimp only [w, u, r']; ring
  have hmu_ev : ∀ i', eval0 (muReg i') = C * oddBorderBlock w0 d' 1 r' (fun _ => Sar) Sar i' (Sum.inr ()) := fun i' => by
    simp only [muReg, map_add, map_sum, map_mul, map_pow, eval0_C0, eval0_shiftedLagReg0,
      eval0_epsLagR, eval0_eps0, zero_mul, Finset.sum_const_zero, add_zero, wR, eval0_coalNodesReg0_sub,
      coalNodesReg0_a, coalNodesReg0_r, oddBorderBlock, Matrix.of_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpr : p = r'
    · subst hpr; simp [Sar, r', char2_add_self]
    · simp only [Sar, if_neg hpr, tourEntry_add]
      change tourEntry (L.adj p.1 a) * lagWt w0 p * C * (w0 p + w0 r') ^ 2 * w0 p ^ i'.1 +
          tourEntry (L.adj p.1 r) * lagWt w0 p * C * (w0 p + w0 r') ^ 2 * w0 p ^ i'.1 =
        C * ((tourEntry (L.adj p.1 a) + tourEntry (L.adj p.1 r)) * lagWt w0 p * (w0 p + w0 r') ^ 2 * w0 p ^ i'.1)
      ring
  -- 4. `(0, 0)` corner: `eps^2 * box1 L w (d' + 1) 0 0` is in `Reg0 K` with `eval0 = 0`!
  let c00Reg : Reg0 K :=
    ∑ p : V, ∑ q : V, C0 (tourEntry (K := K) (L.adj p q)) *
      epsLagAllReg0 har hw0 p * epsLagAllReg0 har hw0 q * (wR p + wR q) ^ 3
  have hc00_val : (c00Reg : RatFunc K) = (P * M * Pᵀ) (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) := by
    rw [hPMP]; dsimp only
    simp only [c00Reg, box1, Matrix.of_apply, Fin.val_zero, pow_zero, mul_one,
      AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_add,
      hteC, epsLagAllReg0_val, hwR_val]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hc00_ev : eval0 c00Reg = 0 := by
    simp only [c00Reg, map_sum, map_mul, map_pow, map_add, eval0_C0, eval0_epsLagAllReg0]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hp : p = a ∨ p = r
    · by_cases hq : q = a ∨ q = r
      · have hwp : eval0 (wR p) = u := by
          rcases hp with rfl | rfl
          · simp only [wR, coalNodesReg0_a, eval0_C0, u, r']
          · simp only [wR, coalNodesReg0_r, map_add, eval0_C0, eval0_eps0, add_zero, u, r']
        have hwq : eval0 (wR q) = u := by
          rcases hq with rfl | rfl
          · simp only [wR, coalNodesReg0_a, eval0_C0, u, r']
          · simp only [wR, coalNodesReg0_r, map_add, eval0_C0, eval0_eps0, add_zero, u, r']
        rw [hwp, hwq, char2_add_self, zero_pow (by decide : 3 ≠ 0), mul_zero]
      · simp only [if_neg hq, mul_zero, zero_mul]
    · simp only [if_neg hp, mul_zero, zero_mul]
  -- Assemble `A : Matrix Idx' Idx' (Reg0 K)` and apply `det_ne_zero_of_scaled_reg0`!
  let A : Matrix Idx' Idx' (Reg0 K) := Matrix.of fun x y =>
    match x, y with
    | Sum.inl i', Sum.inl j' => boxReg i' j'
    | Sum.inl i', Sum.inr (Sum.inl _) => ellReg' i'
    | Sum.inl i', Sum.inr (Sum.inr ()) => muReg i'
    | Sum.inr (Sum.inl _), Sum.inl j' => ellTReg j'
    | Sum.inr (Sum.inr ()), Sum.inl j' => muReg j'
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => c00Reg
    | _, _ => 0
  have hscaled : P * M * Pᵀ = A.map (Reg0 K).subtype := by
    ext x y
    cases x with
    | inl i' =>
      cases y with
      | inl j' => exact (hbox_val i' j').symm
      | inr sy =>
        cases sy with
        | inl c => have hc0 : c = 0 := Fin.ext (by omega); subst hc0; exact (hell_val i').symm
        | inr _ => exact (hmu_val i').symm
    | inr sx =>
      cases sx with
      | inl cx =>
        have hcx : cx = 0 := Fin.ext (by omega); subst hcx
        cases y with
        | inl j' => exact (hellT_val j').symm
        | inr sy =>
          cases sy with
          | inl cy => have hcy : cy = 0 := Fin.ext (by omega); subst hcy; exact hc00_val.symm
          | inr _ => rw [hPMP]; simp [A]
      | inr _ =>
        cases y with
        | inl j' =>
          have hsymm : (P * M * Pᵀ) (Sum.inr (Sum.inr ())) (Sum.inl j') =
              (P * M * Pᵀ) (Sum.inl j') (Sum.inr (Sum.inr ())) := by rw [hPMP, hPMP]
          rw [hsymm]; exact (hmu_val j').symm
        | inr sy =>
          cases sy with
          | inl _ => rw [hPMP]; simp [A]
          | inr _ => rw [hPMP]; simp [A]
  -- Reindex `P` to `Matrix Idx Idx` via `eIdx` to invoke `det_ne_zero_of_scaled_reg0`!
  let D : Matrix Idx' Idx' K := Matrix.diagonal fun
    | Sum.inl _ => (1 : K)
    | Sum.inr _ => C
  have hA_ev : A.map eval0 = D * oddGenBorderedMat L' w0 d' 1 r' (fun _ => Sar) Sar * D := by
    ext x y
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, D, Matrix.map_apply,
      A, Matrix.of_apply]
    cases x with
    | inl i' =>
      cases y with
      | inl j' =>
        simp only [hbox_ev, oddGenBorderedMat, Matrix.fromBlocks_apply₁₁, one_mul, mul_one]
      | inr sy =>
        cases sy with
        | inl c =>
          have hc : c = 0 := Fin.ext (by omega); subst hc
          simp only [hell_ev, oddGenBorderedMat, Matrix.fromBlocks_apply₁₂, one_mul, mul_comm]
        | inr _ =>
          simp only [hmu_ev, oddGenBorderedMat, Matrix.fromBlocks_apply₁₂, one_mul, mul_comm]
    | inr sx =>
      cases sx with
      | inl cx =>
        have hcx : cx = 0 := Fin.ext (by omega); subst hcx
        cases y with
        | inl j' =>
          simp only [hellT_ev, oddGenBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, mul_one]
        | inr sy =>
          cases sy with
          | inl cy =>
            have hcy : cy = 0 := Fin.ext (by omega); subst hcy
            simp only [hc00_ev, oddGenBorderedMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul]
          | inr _ =>
            simp only [map_zero, oddGenBorderedMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul]
      | inr _ =>
        cases y with
        | inl j' =>
          simp only [hmu_ev, oddGenBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, mul_one]
        | inr sy =>
          cases sy with
          | inl _ =>
            simp only [map_zero, oddGenBorderedMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul]
          | inr _ =>
            simp only [map_zero, oddGenBorderedMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul]
  have hA_det0 : (A.map eval0).det ≠ 0 := by
    rw [hA_ev, Matrix.det_mul, Matrix.det_mul]
    have hD_det : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
      cases x with
      | inl _ => exact one_ne_zero
      | inr _ => exact hCne
    exact mul_ne_zero (mul_ne_zero hD_det hdet0) hD_det
  -- Lift `P * M * Pᵀ = A.map subtype` to `Matrix Idx Idx` by reindexing `Idx' ≃ Idx`!
  let U : Matrix Idx Idx (RatFunc K) := P.submatrix eIdx.symm id
  let A' : Matrix Idx Idx (Reg0 K) := A.submatrix eIdx.symm eIdx.symm
  have hscaled' : U * M * Uᵀ = A'.map (Reg0 K).subtype := by
    ext x y
    have h1 : (U * M * Uᵀ) x y = (P * M * Pᵀ) (eIdx.symm x) (eIdx.symm y) := by
      simp only [U, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
    rw [h1, hscaled]; rfl
  have hA'_det0 : (A'.map eval0).det ≠ 0 := by
    have hEq : A'.map eval0 = (A.map eval0).reindex eIdx eIdx := rfl
    rw [hEq, Matrix.det_reindex_self]; exact hA_det0
  exact det_ne_zero_of_scaled_reg0 M U Uᵀ A' hscaled' hA'_det0

/-- **Lemma 3 (Odd Step `j ≥ 2` Coalescing, pole `ε⁻²`):**
Coalescing `a → r` on `oddGenBorderedMat` (`d ≥ 1`) preserves the `μ`-border (dropping `a`)
and prepends the new `ℓ`-border `S_{ar}`! -/
theorem oddGenBordered_coalesce {V K : Type} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    (L : Tournament V) {a r : V} (har : a ≠ r) {d k : ℕ} (hd : 1 ≤ d)
    (ind : Fin k → V → ZMod 2)
    (indMu : V → ZMod 2)
    (w0 : {v : V // v ≠ a} → K) (hw0 : Function.Injective w0)
    (hdet0 :
      let V' := {v : V // v ≠ a}
      let r' : V' := ⟨r, har.symm⟩
      let L' := inducedTournament L (fun v => v ≠ a)
      let ind' : Fin (k + 1) → V' → ZMod 2 :=
        Fin.cons (fun q => if q = r' then 0 else L.adj q.1 a + L.adj q.1 r) (fun c q => ind c q.1)
      (oddGenBorderedMat L' w0 (d - 1) (k + 1) r' ind' (fun q => indMu q.1)).det ≠ 0) :
    ∃ w : V → RatFunc K, Function.Injective w ∧
      (oddGenBorderedMat L w d k r ind indMu).det ≠ 0 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let V' := {v : V // v ≠ a}
  let r' : V' := ⟨r, har.symm⟩
  let u : K := w0 r'
  let C : K := lagWt w0 r'
  have hCne : C ≠ 0 := lagWt_ne_zero hw0 r'
  let L' := inducedTournament L (fun v => v ≠ a)
  let Sar : V' → ZMod 2 := fun q => if q = r' then 0 else L.adj q.1 a + L.adj q.1 r
  let ind' : Fin (k + 1) → V' → ZMod 2 := Fin.cons Sar (fun c q => ind c q.1)
  let w : V → RatFunc K := coalNodes har w0
  let wR : V → Reg0 K := coalNodesReg0 har w0
  have hw_inj : Function.Injective w := coalNodes_injective har hw0
  refine ⟨w, hw_inj, ?_⟩
  let Idx := Fin (d' + 2) ⊕ (Fin k ⊕ Unit)
  let Idx' := Fin (d' + 1) ⊕ (Fin (k + 1) ⊕ Unit)
  let eIdx : Idx' ≃ Idx :=
    { toFun := fun
        | Sum.inl i' => Sum.inl i'.succ
        | Sum.inr (Sum.inl c) => Fin.cases (Sum.inl 0) (fun c₀ => Sum.inr (Sum.inl c₀)) c
        | Sum.inr (Sum.inr ()) => Sum.inr (Sum.inr ())
      invFun := fun
        | Sum.inl i => Fin.cases (Sum.inr (Sum.inl 0)) (fun i' => Sum.inl i') i
        | Sum.inr (Sum.inl c₀) => Sum.inr (Sum.inl c₀.succ)
        | Sum.inr (Sum.inr ()) => Sum.inr (Sum.inr ())
      left_inv := fun
        | Sum.inl _ => by simp
        | Sum.inr (Sum.inl c) => by refine Fin.cases ?_ ?_ c <;> simp
        | Sum.inr (Sum.inr ()) => rfl
      right_inv := fun
        | Sum.inl i => by refine Fin.cases ?_ ?_ i <;> simp
        | Sum.inr (Sum.inl _) => by simp
        | Sum.inr (Sum.inr ()) => rfl }
  let M : Matrix Idx Idx (RatFunc K) := oddGenBorderedMat L w (d' + 1) k r ind indMu
  let P : Matrix Idx' Idx (RatFunc K) := Matrix.of fun x y =>
    match x, y with
    | Sum.inl i', Sum.inl i => if i = i'.succ then 1 else if i = i'.castSucc then (C0 u : RatFunc K) else 0
    | Sum.inr (Sum.inl c), Sum.inl i => if c = 0 ∧ i = 0 then (eps0 (K := K) : RatFunc K) else 0
    | Sum.inr (Sum.inl c), Sum.inr (Sum.inl c₀) => if c = c₀.succ then 1 else 0
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => 1
    | _, _ => 0
  have hP_mul : ∀ {α : Type} [Fintype α] (N : Matrix Idx α (RatFunc K)) (x : Idx') (y : α),
      (P * N) x y = match x with
        | Sum.inl i' => N (Sum.inl i'.succ) y + (C0 u : RatFunc K) * N (Sum.inl i'.castSucc) y
        | Sum.inr (Sum.inl c) => Fin.cases ((eps0 (K := K) : RatFunc K) * N (Sum.inl 0) y)
            (fun c₀ => N (Sum.inr (Sum.inl c₀)) y) c
        | Sum.inr (Sum.inr ()) => N (Sum.inr (Sum.inr ())) y := by
    intro α _ N x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases x with
    | inl i' =>
      have hs2 : (∑ z : Fin k ⊕ Unit, P (Sum.inl i') (Sum.inr z) * N (Sum.inr z) y) = 0 :=
        Finset.sum_eq_zero fun z _ => by cases z <;> simp [P]
      rw [hs2, add_zero]
      have hpair : ∀ i : Fin (d' + 2),
          P (Sum.inl i') (Sum.inl i) * N (Sum.inl i) y =
            (if i = i'.succ then N (Sum.inl i'.succ) y else 0) +
            (if i = i'.castSucc then (C0 u : RatFunc K) * N (Sum.inl i'.castSucc) y else 0) := fun i => by
        have hne : i'.succ ≠ i'.castSucc := fun h => by have := congrArg Fin.val h; simp at this
        simp only [P, Matrix.of_apply]
        by_cases h1 : i = i'.succ
        · subst h1; simp [hne]
        · by_cases h2 : i = i'.castSucc
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    | inr s =>
      cases s with
      | inl c =>
        refine Fin.cases ?_ (fun c₀ => ?_) c
        · have hs2 : (∑ z : Fin k ⊕ Unit, P (Sum.inr (Sum.inl 0)) (Sum.inr z) * N (Sum.inr z) y) = 0 :=
            Finset.sum_eq_zero fun z _ => by cases z <;> simp [P, (Fin.succ_ne_zero _).symm]
          rw [hs2, add_zero, Finset.sum_eq_single (0 : Fin (d' + 2))]
          · simp [P]
          · intro i _ hne; simp [P, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hs1 : (∑ i : Fin (d' + 2), P (Sum.inr (Sum.inl c₀.succ)) (Sum.inl i) * N (Sum.inl i) y) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp [P]
          rw [hs1, zero_add, Fintype.sum_sum_type]
          have hsu : (∑ u : Unit, P (Sum.inr (Sum.inl c₀.succ)) (Sum.inr (Sum.inr u)) * N (Sum.inr (Sum.inr u)) y) = 0 := by
            simp [P]
          rw [hsu, add_zero, Finset.sum_eq_single c₀]
          · simp [P]
          · intro c₁ _ hne; simp [P, Fin.succ_inj, hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      | inr _ =>
        have hs1 : (∑ i : Fin (d' + 2), P (Sum.inr (Sum.inr ())) (Sum.inl i) * N (Sum.inl i) y) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [P]
        rw [hs1, zero_add, Fintype.sum_sum_type]
        have hsk : (∑ c : Fin k, P (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl c)) * N (Sum.inr (Sum.inl c)) y) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [P]
        rw [hsk, zero_add]; simp [P]
  have hR : ∀ (N : Matrix Idx' Idx (RatFunc K)) (a b : Idx'),
      (N * Pᵀ) a b = match b with
        | Sum.inl j' => N a (Sum.inl j'.succ) + (C0 u : RatFunc K) * N a (Sum.inl j'.castSucc)
        | Sum.inr (Sum.inl c) => Fin.cases ((eps0 (K := K) : RatFunc K) * N a (Sum.inl 0))
            (fun c₀ => N a (Sum.inr (Sum.inl c₀))) c
        | Sum.inr (Sum.inr ()) => N a (Sum.inr (Sum.inr ())) := fun N a b => by
    have hT : (P * Nᵀ) b a = (N * Pᵀ) a b := by
      rw [← Matrix.transpose_apply (N * Pᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← hT, hP_mul Nᵀ b a]; cases b <;> rfl
  have hsplit_a : ∀ {α : Type} [AddCommMonoid α] (g : V → α), (∑ v : V, g v) = g a + ∑ v' : V', g v'.1 :=
    fun g => sum_split_a a g
  have hsplit_r' : ∀ {α : Type} [AddCommMonoid α] (g : V' → α),
      (∑ v' : V', g v') = g r' + ∑ v' ∈ (Finset.univ : Finset V').erase r', g v' :=
    fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ r')).symm
  have hteC : ∀ b : ZMod 2, (C0 (tourEntry (K := K) b) : RatFunc K) = tourEntry (K := RatFunc K) b :=
    fun b => by rw [C0_val, tourEntry_map]
  have hwa_u : w a + (C0 u : RatFunc K) = 0 := by
    simp only [w, coalNodes, coalNodesReg0_a, u]; exact char2_add_self _
  let qLagOrZero : V' → Reg0 K := fun q => if hqr : q = r' then 0 else lagOtherReg0 har hw0 q hqr
  -- Build the `Reg0 K` entries for every block of `P * M * Pᵀ`!
  -- (a) Box `(i', j')`:
  let boxReg : Fin (d' + 1) → Fin (d' + 1) → Reg0 K := fun i' j' =>
    ∑ p : V', ∑ q : V', C0 (tourEntry (K := K) (L'.adj p q)) *
      shiftedLagReg0 har hw0 p * shiftedLagReg0 har hw0 q *
      (wR p.1 + wR q.1) ^ 3 * wR p.1 ^ i'.1 * wR q.1 ^ j'.1
  -- (b) New border `c = 0`:
  let ell0Reg : Fin (d' + 1) → Reg0 K := fun i' =>
    (∑ p : V', C0 (tourEntry (K := K) (L.adj p.1 a)) * shiftedLagReg0 har hw0 p * C0 C *
        (wR p.1 + wR a) ^ 3 * wR p.1 ^ i'.1) +
    (∑ p : V', C0 (tourEntry (K := K) (L.adj p.1 r)) * shiftedLagReg0 har hw0 p * epsLagR har hw0 *
        (wR p.1 + wR r) ^ 3 * wR p.1 ^ i'.1) +
    (∑ p : V', ∑ q : V', eps0 * C0 (tourEntry (K := K) (L.adj p.1 q.1)) * shiftedLagReg0 har hw0 p *
        qLagOrZero q * (wR p.1 + wR q.1) ^ 3 * wR p.1 ^ i'.1)
  let ell0TReg : Fin (d' + 1) → Reg0 K := fun j' =>
    (∑ q : V', C0 (tourEntry (K := K) (L.adj a q.1)) * C0 C * shiftedLagReg0 har hw0 q *
        (wR a + wR q.1) ^ 3 * wR q.1 ^ j'.1) +
    (∑ q : V', C0 (tourEntry (K := K) (L.adj r q.1)) * epsLagR har hw0 * shiftedLagReg0 har hw0 q *
        (wR r + wR q.1) ^ 3 * wR q.1 ^ j'.1) +
    (∑ p : V', ∑ q : V', eps0 * C0 (tourEntry (K := K) (L.adj p.1 q.1)) * qLagOrZero p *
        shiftedLagReg0 har hw0 q * (wR p.1 + wR q.1) ^ 3 * wR q.1 ^ j'.1)
  -- (c) Old `ℓ`-border `c₀.succ` (`(w q + u) * lagWt w q = shiftedLagReg0 q`, `q = a` killed!):
  let ellOldReg : Fin (d' + 1) → Fin k → Reg0 K := fun i' c₀ =>
    ∑ q : V', C0 (tourEntry (K := K) (ind c₀ q.1)) * shiftedLagReg0 har hw0 q *
      (wR q.1 + wR r) ^ 3 * wR q.1 ^ i'.1
  -- (d) Retained `μ`-border:
  let muOldReg : Fin (d' + 1) → Reg0 K := fun i' =>
    ∑ q : V', C0 (tourEntry (K := K) (indMu q.1)) * shiftedLagReg0 har hw0 q *
      (wR q.1 + wR r) ^ 2 * wR q.1 ^ i'.1
  -- (e) Corner `(0, 0)`, `(0, c₀.succ)`, `(0, ())` — ALL vanish at `ε = 0`!
  let c00Reg : Reg0 K :=
    ∑ p : V, ∑ q : V, C0 (tourEntry (K := K) (L.adj p q)) *
      epsLagAllReg0 har hw0 p * epsLagAllReg0 har hw0 q * (wR p + wR q) ^ 3
  let c0EllReg : Fin k → Reg0 K := fun c₀ =>
    ∑ q : V, C0 (tourEntry (K := K) (ind c₀ q)) * epsLagAllReg0 har hw0 q * (wR q + wR r) ^ 3
  let c0MuReg : Reg0 K :=
    ∑ q : V, C0 (tourEntry (K := K) (indMu q)) * epsLagAllReg0 har hw0 q * (wR q + wR r) ^ 2
  -- Assemble `A : Matrix Idx' Idx' (Reg0 K)`!
  let A : Matrix Idx' Idx' (Reg0 K) := Matrix.of fun x y =>
    match x, y with
    | Sum.inl i', Sum.inl j' => boxReg i' j'
    | Sum.inl i', Sum.inr (Sum.inl c) => Fin.cases (ell0Reg i') (fun c₀ => ellOldReg i' c₀) c
    | Sum.inl i', Sum.inr (Sum.inr ()) => muOldReg i'
    | Sum.inr (Sum.inl c), Sum.inl j' => Fin.cases (ell0TReg j') (fun c₀ => ellOldReg j' c₀) c
    | Sum.inr (Sum.inr ()), Sum.inl j' => muOldReg j'
    | Sum.inr (Sum.inl c₁), Sum.inr (Sum.inl c₂) =>
        Fin.cases (Fin.cases c00Reg c0EllReg c₂) (fun c₁' => Fin.cases (c0EllReg c₁') (fun _ => 0) c₂) c₁
    | Sum.inr (Sum.inl c₁), Sum.inr (Sum.inr ()) => Fin.cases c0MuReg (fun _ => 0) c₁
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl c₂) => Fin.cases c0MuReg (fun _ => 0) c₂
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => 0
  have hwR_val : ∀ v : V, (wR v : RatFunc K) = w v := fun _ => rfl
  -- Verify `P * M * Pᵀ = A.map subtype` entrywise!
  have hscaled : P * M * Pᵀ = A.map (Reg0 K).subtype := by
    ext x y
    rw [Matrix.map_apply, Subring.coe_subtype, hR (P * M) x y]
    cases x with
    | inl i' =>
      cases y with
      | inl j' =>
        dsimp only; rw [hP_mul M, hP_mul M]
        simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₁₁, box1, Matrix.of_apply,
          Fin.val_succ, Fin.val_castSucc, A, boxReg, AddSubmonoidClass.coe_finsetSum,
          Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_add, hteC, shiftedLagReg0_val]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [hsplit_a]
        have ha1 : (∑ q : V, (tourEntry (K := RatFunc K) (L.adj a q) * lagWt w a * lagWt w q * (w a + w q) ^ 3 * w a ^ (i'.1 + 1) * w q ^ (j'.1 + 1) +
            C0 u * (tourEntry (L.adj a q) * lagWt w a * lagWt w q * (w a + w q) ^ 3 * w a ^ i'.1 * w q ^ (j'.1 + 1)) +
            C0 u * (tourEntry (L.adj a q) * lagWt w a * lagWt w q * (w a + w q) ^ 3 * w a ^ (i'.1 + 1) * w q ^ j'.1 +
            C0 u * (tourEntry (L.adj a q) * lagWt w a * lagWt w q * (w a + w q) ^ 3 * w a ^ i'.1 * w q ^ j'.1)))) = 0 :=
          Finset.sum_eq_zero fun q _ => by
            have hfac : ∀ t : RatFunc K,
                t * w a ^ (i'.1 + 1) * w q ^ (j'.1 + 1) + C0 u * (t * w a ^ i'.1 * w q ^ (j'.1 + 1)) +
                C0 u * (t * w a ^ (i'.1 + 1) * w q ^ j'.1 + C0 u * (t * w a ^ i'.1 * w q ^ j'.1)) =
                t * (w a + C0 u) * (w q + C0 u) * w a ^ i'.1 * w q ^ j'.1 := fun t => by
              rw [pow_succ, pow_succ]; ring
            rw [hfac, hwa_u]; ring
        rw [ha1, zero_add]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hsplit_a]
        have ha2 : tourEntry (K := RatFunc K) (L.adj p.1 a) * lagWt w p.1 * lagWt w a * (w p.1 + w a) ^ 3 * w p.1 ^ (i'.1 + 1) * w a ^ (j'.1 + 1) +
            C0 u * (tourEntry (L.adj p.1 a) * lagWt w p.1 * lagWt w a * (w p.1 + w a) ^ 3 * w p.1 ^ i'.1 * w a ^ (j'.1 + 1)) +
            C0 u * (tourEntry (L.adj p.1 a) * lagWt w p.1 * lagWt w a * (w p.1 + w a) ^ 3 * w p.1 ^ (i'.1 + 1) * w a ^ j'.1 +
            C0 u * (tourEntry (L.adj p.1 a) * lagWt w p.1 * lagWt w a * (w p.1 + w a) ^ 3 * w p.1 ^ i'.1 * w a ^ j'.1)) = 0 := by
          have hfac : ∀ t : RatFunc K,
              t * w p.1 ^ (i'.1 + 1) * w a ^ (j'.1 + 1) + C0 u * (t * w p.1 ^ i'.1 * w a ^ (j'.1 + 1)) +
              C0 u * (t * w p.1 ^ (i'.1 + 1) * w a ^ j'.1 + C0 u * (t * w p.1 ^ i'.1 * w a ^ j'.1)) =
              t * (w p.1 + C0 u) * (w a + C0 u) * w p.1 ^ i'.1 * w a ^ j'.1 := fun t => by
            rw [pow_succ, pow_succ]; ring
          rw [hfac, hwa_u]; ring
        rw [ha2, zero_add]
        refine Finset.sum_congr rfl fun q _ => by
          change _ = tourEntry (L.adj p.1 q.1) * ((w p.1 + C0 u) * lagWt w p.1) * ((w q.1 + C0 u) * lagWt w q.1) *
            (w p.1 + w q.1) ^ 3 * w p.1 ^ i'.1 * w q.1 ^ j'.1
          rw [pow_succ, pow_succ]; ring
      | inr sy =>
        cases sy with
        | inl c =>
          refine Fin.cases ?_ (fun c₀ => ?_) c
          · simp only [Fin.cases_zero]; rw [hP_mul M]
            simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₁₁, box1, Matrix.of_apply,
              Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.val_castSucc, A,
              Fin.cases_zero, ell0Reg, Subring.coe_add, AddSubmonoidClass.coe_finsetSum,
              Subring.coe_mul, SubmonoidClass.coe_pow, hteC, shiftedLagReg0_val, epsLagR_val,
              hwR_val]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            have hfac : (∑ p : V, ((∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w p ^ (i'.1 + 1)) +
                C0 u * ∑ q : V, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w p ^ i'.1)) =
                ∑ p : V, ∑ q : V, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * (w p + C0 u) * w p ^ i'.1 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => by rw [pow_succ]; ring
            rw [hfac, hsplit_a]
            have ha1 : (∑ q : V, tourEntry (K := RatFunc K) (L.adj a q) * lagWt w a * lagWt w q *
                (w a + w q) ^ 3 * (w a + C0 u) * w a ^ i'.1) = 0 :=
              Finset.sum_eq_zero fun q _ => by rw [hwa_u]; ring
            rw [ha1, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hsplit_a, hsplit_r', hsplit_r' (fun q : V' => _)]
            have hqr0 : (qLagOrZero r' : RatFunc K) = 0 := by simp [qLagOrZero]
            rw [hqr0, mul_zero, zero_mul, zero_mul, zero_add]
            have hrest : (∑ q ∈ (Finset.univ : Finset V').erase r',
                  (eps0 (K := K) : RatFunc K) * tourEntry (L.adj p.1 q.1) * ((w p.1 + C0 u) * lagWt w p.1) *
                    (qLagOrZero q : RatFunc K) * (w p.1 + w q.1) ^ 3 * w p.1 ^ i'.1) =
                (eps0 (K := K) : RatFunc K) * ∑ q ∈ (Finset.univ : Finset V').erase r',
                  tourEntry (L.adj p.1 q.1) * lagWt w p.1 * lagWt w q.1 * (w p.1 + w q.1) ^ 3 * (w p.1 + C0 u) * w p.1 ^ i'.1 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q hq => ?_
              have hne : q ≠ r' := Finset.ne_of_mem_erase hq
              have hqv : (qLagOrZero q : RatFunc K) = lagWt w q.1 := by
                dsimp only [qLagOrZero]; rw [dif_neg hne, lagOtherReg0_val har hw0 q hne]
              rw [hqv]; ring
            have hC_a : (C0 C : RatFunc K) = (eps0 (K := K) : RatFunc K) * lagWt w a := epsLagA_val har w0
            rw [hrest, hC_a, mul_add (eps0 (K := K) : RatFunc K), mul_add (eps0 (K := K) : RatFunc K)]
            dsimp only [w, u, r']; ring
          · simp only [Fin.cases_succ]; rw [hP_mul M]
            simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₁₂, oddBorderBlock, Matrix.of_apply,
              Fin.val_succ, Fin.val_castSucc, A, Fin.cases_succ, ellOldReg,
              AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow,
              Subring.coe_add, hteC, shiftedLagReg0_val, hwR_val]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, hsplit_a]
            have ha1 : tourEntry (K := RatFunc K) (ind c₀ a) * lagWt w a * (w a + w r) ^ 3 * w a ^ (i'.1 + 1) +
                C0 u * (tourEntry (ind c₀ a) * lagWt w a * (w a + w r) ^ 3 * w a ^ i'.1) = 0 := by
              have : ∀ t : RatFunc K, t * w a ^ (i'.1 + 1) + C0 u * (t * w a ^ i'.1) = t * (w a + C0 u) * w a ^ i'.1 :=
                fun t => by rw [pow_succ]; ring
              rw [this, hwa_u]; ring
            rw [ha1, zero_add]
            refine Finset.sum_congr rfl fun q _ => by
              change _ = tourEntry (ind c₀ q.1) * ((w q.1 + C0 u) * lagWt w q.1) * (w q.1 + w r) ^ 3 * w q.1 ^ i'.1
              rw [pow_succ]; ring
        | inr _ =>
          dsimp only; rw [hP_mul M]
          simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₁₂, oddBorderBlock, Matrix.of_apply,
            Fin.val_succ, Fin.val_castSucc, A, muOldReg,
            AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow,
            Subring.coe_add, hteC, shiftedLagReg0_val]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, hsplit_a]
          have ha1 : tourEntry (K := RatFunc K) (indMu a) * lagWt w a * (w a + w r) ^ 2 * w a ^ (i'.1 + 1) +
              C0 u * (tourEntry (indMu a) * lagWt w a * (w a + w r) ^ 2 * w a ^ i'.1) = 0 := by
            have : ∀ t : RatFunc K, t * w a ^ (i'.1 + 1) + C0 u * (t * w a ^ i'.1) = t * (w a + C0 u) * w a ^ i'.1 :=
              fun t => by rw [pow_succ]; ring
            rw [this, hwa_u]; ring
          rw [ha1, zero_add]
          refine Finset.sum_congr rfl fun q _ => by
            change _ = tourEntry (indMu q.1) * ((w q.1 + C0 u) * lagWt w q.1) * (w q.1 + w r) ^ 2 * w q.1 ^ i'.1
            rw [pow_succ]; ring
    | inr sx =>
      cases sx with
      | inl cx =>
        cases y with
        | inl j' =>
          refine Fin.cases ?_ (fun c₀ => ?_) cx
          · dsimp only; rw [hP_mul M, hP_mul M]
            simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₁₁, box1, Matrix.of_apply,
              Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.val_castSucc, A,
              Fin.cases_zero, ell0TReg, Subring.coe_add, AddSubmonoidClass.coe_finsetSum,
              Subring.coe_mul, SubmonoidClass.coe_pow, hteC, shiftedLagReg0_val, epsLagR_val,
              hwR_val]
            rw [← mul_assoc, mul_comm (C0 u : RatFunc K), mul_assoc, ← mul_add]
            have hfac : ((∑ p : V, ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w q ^ (j'.1 + 1)) +
                C0 u * ∑ p : V, ∑ q : V, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w q ^ j'.1) =
                ∑ q : V, ∑ p : V, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * (w q + C0 u) * w q ^ j'.1 := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              have h1 : (∑ p : V, ((∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w q ^ (j'.1 + 1)) +
                  C0 u * ∑ q : V, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w q ^ j'.1)) =
                  ∑ p : V, ∑ q : V, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * (w q + C0 u) * w q ^ j'.1 := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun q _ => by rw [pow_succ]; ring
              rw [h1, Finset.sum_comm]
            rw [hfac, hsplit_a]
            have ha1 : (∑ p : V, tourEntry (K := RatFunc K) (L.adj p a) * lagWt w p * lagWt w a *
                (w p + w a) ^ 3 * (w a + C0 u) * w a ^ j'.1) = 0 :=
              Finset.sum_eq_zero fun p _ => by rw [hwa_u]; ring
            rw [ha1, zero_add, Finset.mul_sum,
              Finset.sum_comm (s := (Finset.univ : Finset V')) (t := (Finset.univ : Finset V')),
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [hsplit_a, hsplit_r', hsplit_r' (fun p : V' => _)]
            have hpr0 : (qLagOrZero r' : RatFunc K) = 0 := by simp [qLagOrZero]
            rw [hpr0, mul_zero, zero_mul, zero_mul, zero_mul, zero_add]
            have hrest : (∑ p ∈ (Finset.univ : Finset V').erase r',
                  (eps0 (K := K) : RatFunc K) * tourEntry (L.adj p.1 q.1) *
                    (qLagOrZero p : RatFunc K) *
                    ((w q.1 + C0 u) * lagWt w q.1) * (w p.1 + w q.1) ^ 3 * w q.1 ^ j'.1) =
                (eps0 (K := K) : RatFunc K) * ∑ p ∈ (Finset.univ : Finset V').erase r',
                  tourEntry (L.adj p.1 q.1) * lagWt w p.1 * lagWt w q.1 * (w p.1 + w q.1) ^ 3 * (w q.1 + C0 u) * w q.1 ^ j'.1 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hne : p ≠ r' := Finset.ne_of_mem_erase hp
              have hpv : (qLagOrZero p : RatFunc K) = lagWt w p.1 := by
                dsimp only [qLagOrZero]; rw [dif_neg hne, lagOtherReg0_val har hw0 p hne]
              rw [hpv]; ring
            have hC_a : (C0 C : RatFunc K) = (eps0 (K := K) : RatFunc K) * lagWt w a := epsLagA_val har w0
            rw [hrest, hC_a, mul_add (eps0 (K := K) : RatFunc K), mul_add (eps0 (K := K) : RatFunc K)]
            dsimp only [w, u, r']; ring
          · dsimp only; rw [hP_mul M, hP_mul M]
            simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
              oddBorderBlock, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, A,
              Fin.cases_succ, ellOldReg, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
              SubmonoidClass.coe_pow, Subring.coe_add, hteC, shiftedLagReg0_val, hwR_val]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, hsplit_a]
            have ha1 : tourEntry (K := RatFunc K) (ind c₀ a) * lagWt w a * (w a + w r) ^ 3 * w a ^ (j'.1 + 1) +
                C0 u * (tourEntry (ind c₀ a) * lagWt w a * (w a + w r) ^ 3 * w a ^ j'.1) = 0 := by
              have : ∀ t : RatFunc K, t * w a ^ (j'.1 + 1) + C0 u * (t * w a ^ j'.1) = t * (w a + C0 u) * w a ^ j'.1 :=
                fun t => by rw [pow_succ]; ring
              rw [this, hwa_u]; ring
            rw [ha1, zero_add]
            refine Finset.sum_congr rfl fun q _ => by
              change _ = tourEntry (ind c₀ q.1) * ((w q.1 + C0 u) * lagWt w q.1) * (w q.1 + w r) ^ 3 * w q.1 ^ j'.1
              rw [pow_succ]; ring
        | inr sy =>
          cases sy with
          | inl cy =>
            refine Fin.cases ?_ (fun c₁' => ?_) cx <;> refine Fin.cases ?_ (fun c₂' => ?_) cy
            · simp only [Fin.cases_zero]; rw [hP_mul M]
              simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₁₁, box1, Matrix.of_apply,
                Fin.val_zero, pow_zero, mul_one, A, Fin.cases_zero, c00Reg,
                AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow,
                Subring.coe_add, hteC, epsLagAllReg0_val, hwR_val]
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
            · simp only [Fin.cases_succ]; rw [hP_mul M]
              simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₁₂, oddBorderBlock, Matrix.of_apply,
                Fin.val_zero, pow_zero, mul_one, A, Fin.cases_zero, Fin.cases_succ,
                c0EllReg, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow,
                Subring.coe_add, hteC, epsLagAllReg0_val, hwR_val]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
            · simp only [Fin.cases_zero]; rw [hP_mul M]
              simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
                oddBorderBlock, Matrix.of_apply, Fin.val_zero, pow_zero, mul_one, A,
                Fin.cases_zero, Fin.cases_succ, c0EllReg, AddSubmonoidClass.coe_finsetSum,
                Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_add, hteC, epsLagAllReg0_val, hwR_val]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
            · simp only [Fin.cases_succ]; rw [hP_mul M]
              simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
                A, Matrix.of_apply, Fin.cases_succ, ZeroMemClass.coe_zero]
          | inr _ =>
            refine Fin.cases ?_ (fun c₁' => ?_) cx
            · dsimp only; rw [hP_mul M]
              simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₁₂, oddBorderBlock, Matrix.of_apply,
                Fin.val_zero, pow_zero, mul_one, A, Fin.cases_zero, c0MuReg,
                AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow,
                Subring.coe_add, hteC, epsLagAllReg0_val, hwR_val]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
            · dsimp only; rw [hP_mul M]
              simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
                A, Matrix.of_apply, Fin.cases_succ, ZeroMemClass.coe_zero]
      | inr _ =>
        cases y with
        | inl j' =>
          dsimp only; rw [hP_mul M, hP_mul M]
          simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
            oddBorderBlock, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, A,
            muOldReg, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow,
            Subring.coe_add, hteC, shiftedLagReg0_val, hwR_val]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, hsplit_a]
          have ha1 : tourEntry (K := RatFunc K) (indMu a) * lagWt w a * (w a + w r) ^ 2 * w a ^ (j'.1 + 1) +
              C0 u * (tourEntry (indMu a) * lagWt w a * (w a + w r) ^ 2 * w a ^ j'.1) = 0 := by
            have : ∀ t : RatFunc K, t * w a ^ (j'.1 + 1) + C0 u * (t * w a ^ j'.1) = t * (w a + C0 u) * w a ^ j'.1 :=
              fun t => by rw [pow_succ]; ring
            rw [this, hwa_u]; ring
          rw [ha1, zero_add]
          refine Finset.sum_congr rfl fun q _ => by
            change _ = tourEntry (indMu q.1) * ((w q.1 + C0 u) * lagWt w q.1) * (w q.1 + w r) ^ 2 * w q.1 ^ j'.1
            rw [pow_succ]; ring
        | inr sy =>
          cases sy with
          | inl cy =>
            refine Fin.cases ?_ (fun c₂' => ?_) cy
            · simp only [Fin.cases_zero]; rw [hP_mul M]
              simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
                oddBorderBlock, Matrix.of_apply, Fin.val_zero, pow_zero, mul_one, A,
                Fin.cases_zero, c0MuReg, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
                SubmonoidClass.coe_pow, Subring.coe_add, hteC, epsLagAllReg0_val, hwR_val]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
            · simp only [Fin.cases_succ]; rw [hP_mul M]
              simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
                A, Matrix.of_apply, Fin.cases_succ, ZeroMemClass.coe_zero]
          | inr _ =>
            dsimp only; rw [hP_mul M]
            simp only [M, oddGenBorderedMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              A, Matrix.of_apply, ZeroMemClass.coe_zero]
  -- Evaluate `A.map eval0 = D * oddGenBorderedMat L' w0 d' (k + 1) r' ind' (fun q => indMu q.1) * D`!
  have hc00_ev : eval0 c00Reg = 0 := by
    simp only [c00Reg, map_sum, map_mul, map_pow, map_add, eval0_C0, eval0_epsLagAllReg0]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hp : p = a ∨ p = r
    · by_cases hq : q = a ∨ q = r
      · have hwp : eval0 (wR p) = u := by
          rcases hp with rfl | rfl
          · simp only [wR, coalNodesReg0_a, eval0_C0, u, r']
          · simp only [wR, coalNodesReg0_r, map_add, eval0_C0, eval0_eps0, add_zero, u, r']
        have hwq : eval0 (wR q) = u := by
          rcases hq with rfl | rfl
          · simp only [wR, coalNodesReg0_a, eval0_C0, u, r']
          · simp only [wR, coalNodesReg0_r, map_add, eval0_C0, eval0_eps0, add_zero, u, r']
        rw [hwp, hwq, char2_add_self, zero_pow (by decide : 3 ≠ 0), mul_zero]
      · simp only [if_neg hq, mul_zero, zero_mul]
    · simp only [if_neg hp, mul_zero, zero_mul]
  have hc0Ell_ev : ∀ c₀, eval0 (c0EllReg c₀) = 0 := fun c₀ => by
    simp only [c0EllReg, map_sum, map_mul, map_pow, map_add, eval0_C0, eval0_epsLagAllReg0]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q = a ∨ q = r
    · have hwq : eval0 (wR q) = u := by
        rcases hq with rfl | rfl
        · simp only [wR, coalNodesReg0_a, eval0_C0, u, r']
        · simp only [wR, coalNodesReg0_r, map_add, eval0_C0, eval0_eps0, add_zero, u, r']
      have hwr : eval0 (wR r) = u := by simp only [wR, coalNodesReg0_r, map_add, eval0_C0, eval0_eps0, add_zero, u, r']
      rw [hwq, hwr, char2_add_self, zero_pow (by decide : 3 ≠ 0), mul_zero]
    · simp only [if_neg hq, mul_zero, zero_mul]
  have hc0Mu_ev : eval0 c0MuReg = 0 := by
    simp only [c0MuReg, map_sum, map_mul, map_pow, map_add, eval0_C0, eval0_epsLagAllReg0]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q = a ∨ q = r
    · have hwq : eval0 (wR q) = u := by
        rcases hq with rfl | rfl
        · simp only [wR, coalNodesReg0_a, eval0_C0, u, r']
        · simp only [wR, coalNodesReg0_r, map_add, eval0_C0, eval0_eps0, add_zero, u, r']
      have hwr : eval0 (wR r) = u := by simp only [wR, coalNodesReg0_r, map_add, eval0_C0, eval0_eps0, add_zero, u, r']
      rw [hwq, hwr, char2_add_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · simp only [if_neg hq, mul_zero, zero_mul]
  have hell0_ev : ∀ i', eval0 (ell0Reg i') = C * oddBorderBlock w0 d' (k + 1) r' ind' (fun q => indMu q.1) i' (Sum.inl 0) := fun i' => by
    simp only [ell0Reg, map_add, map_sum, map_mul, map_pow, eval0_C0, eval0_shiftedLagReg0,
      eval0_epsLagR, eval0_eps0, zero_mul, Finset.sum_const_zero, add_zero, wR, eval0_coalNodesReg0_sub,
      coalNodesReg0_a, coalNodesReg0_r, oddBorderBlock, Matrix.of_apply, ind', Fin.cons_zero, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpr : p = r'
    · subst hpr; simp [Sar, r', char2_add_self]
    · simp only [Sar, if_neg hpr, tourEntry_add]
      change tourEntry (L.adj p.1 a) * lagWt w0 p * C * (w0 p + w0 r') ^ 3 * w0 p ^ i'.1 +
          tourEntry (L.adj p.1 r) * lagWt w0 p * C * (w0 p + w0 r') ^ 3 * w0 p ^ i'.1 =
        C * ((tourEntry (L.adj p.1 a) + tourEntry (L.adj p.1 r)) * lagWt w0 p * (w0 p + w0 r') ^ 3 * w0 p ^ i'.1)
      ring
  have hell0T_ev : ∀ j', eval0 (ell0TReg j') = C * oddBorderBlock w0 d' (k + 1) r' ind' (fun q => indMu q.1) j' (Sum.inl 0) := fun j' => by
    simp only [ell0TReg, map_add, map_sum, map_mul, map_pow, eval0_C0, eval0_shiftedLagReg0,
      eval0_epsLagR, eval0_eps0, zero_mul, Finset.sum_const_zero, add_zero, wR, eval0_coalNodesReg0_sub,
      coalNodesReg0_a, coalNodesReg0_r, oddBorderBlock, Matrix.of_apply, ind', Fin.cons_zero, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hqr : q = r'
    · subst hqr; simp [Sar, r', char2_add_self]
    · have hqa : q.1 ≠ a := q.2
      have hqr1 : q.1 ≠ r := fun h => hqr (Subtype.ext h)
      have hflip : L.adj a q.1 + L.adj r q.1 = L.adj q.1 a + L.adj q.1 r := by
        have c1 := L.complete q.1 a hqa
        have c2 := L.complete q.1 r hqr1
        have h2 : ∀ x y z w : ZMod 2, x + y = 1 → z + w = 1 → y + w = x + z := by decide
        exact h2 _ _ _ _ c1 c2
      simp only [Sar, if_neg hqr, ← hflip, tourEntry_add]
      change tourEntry (L.adj a q.1) * C * lagWt w0 q * (w0 r' + w0 q) ^ 3 * w0 q ^ j'.1 +
          tourEntry (L.adj r q.1) * C * lagWt w0 q * (w0 r' + w0 q) ^ 3 * w0 q ^ j'.1 =
        C * ((tourEntry (L.adj a q.1) + tourEntry (L.adj r q.1)) * lagWt w0 q * (w0 q + w0 r') ^ 3 * w0 q ^ j'.1)
      ring
  let D : Matrix Idx' Idx' K := Matrix.diagonal fun
    | Sum.inr (Sum.inl c) => if c = 0 then C else 1
    | _ => 1
  have hA_ev : A.map eval0 = D * oddGenBorderedMat L' w0 d' (k + 1) r' ind' (fun q => indMu q.1) * D := by
    ext x y
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, D, Matrix.map_apply, A, Matrix.of_apply]
    cases x with
    | inl i' =>
      cases y with
      | inl j' =>
        simp only [boxReg, box1, oddGenBorderedMat, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
          map_sum, map_mul, map_pow, map_add, eval0_C0, eval0_shiftedLagReg0, wR,
          eval0_coalNodesReg0_sub, one_mul, mul_one]; rfl
      | inr sy =>
        cases sy with
        | inl cy =>
          refine Fin.cases ?_ (fun c₀ => ?_) cy
          · simp only [Fin.cases_zero, ↓reduceIte, hell0_ev, oddGenBorderedMat, Matrix.fromBlocks_apply₁₂,
              one_mul, mul_comm]
          · simp only [Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, ellOldReg, map_sum, map_mul,
              map_pow, map_add, eval0_C0, eval0_shiftedLagReg0, wR, eval0_coalNodesReg0_sub,
              coalNodesReg0_r, oddGenBorderedMat, Matrix.fromBlocks_apply₁₂, oddBorderBlock,
              Matrix.of_apply, ind', Fin.cons_succ, one_mul, mul_one, eval0_eps0, add_zero, r']; rfl
        | inr _ =>
          simp only [muOldReg, map_sum, map_mul, map_pow, map_add, eval0_C0, eval0_shiftedLagReg0,
            wR, eval0_coalNodesReg0_sub, coalNodesReg0_r, oddGenBorderedMat, Matrix.fromBlocks_apply₁₂,
            oddBorderBlock, Matrix.of_apply, one_mul, mul_one, eval0_eps0, add_zero, r']; rfl
    | inr sx =>
      cases sx with
      | inl cx =>
        cases y with
        | inl j' =>
          refine Fin.cases ?_ (fun c₀ => ?_) cx
          · simp only [Fin.cases_zero, ↓reduceIte, hell0T_ev, oddGenBorderedMat, Matrix.fromBlocks_apply₂₁,
              Matrix.transpose_apply, mul_one]
          · simp only [Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, ellOldReg, map_sum, map_mul,
              map_pow, map_add, eval0_C0, eval0_shiftedLagReg0, wR, eval0_coalNodesReg0_sub,
              coalNodesReg0_r, oddGenBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
              oddBorderBlock, Matrix.of_apply, ind', Fin.cons_succ, one_mul, mul_one, eval0_eps0, add_zero, r']; rfl
        | inr sy =>
          cases sy with
          | inl cy =>
            refine Fin.cases ?_ (fun c₁' => ?_) cx <;> refine Fin.cases ?_ (fun c₂' => ?_) cy <;>
              simp [hc00_ev, hc0Ell_ev, oddGenBorderedMat]
          | inr _ =>
            refine Fin.cases ?_ (fun c₁' => ?_) cx <;> simp [hc0Mu_ev, oddGenBorderedMat]
      | inr _ =>
        cases y with
        | inl j' =>
          simp only [muOldReg, map_sum, map_mul, map_pow, map_add, eval0_C0, eval0_shiftedLagReg0,
            wR, eval0_coalNodesReg0_sub, coalNodesReg0_r, oddGenBorderedMat, Matrix.fromBlocks_apply₂₁,
            Matrix.transpose_apply, oddBorderBlock, Matrix.of_apply, one_mul, mul_one, eval0_eps0, add_zero, r']; rfl
        | inr sy =>
          cases sy with
          | inl cy => refine Fin.cases ?_ (fun c₂' => ?_) cy <;> simp [hc0Mu_ev, oddGenBorderedMat]
          | inr _ => simp [oddGenBorderedMat]
  have hA_det0 : (A.map eval0).det ≠ 0 := by
    rw [hA_ev, Matrix.det_mul, Matrix.det_mul]
    have hD_det : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
      cases x with
      | inl _ => exact one_ne_zero
      | inr s =>
        cases s with
        | inl c => by_cases hc : c = 0 <;> simp [hc, hCne]
        | inr _ => exact one_ne_zero
    exact mul_ne_zero (mul_ne_zero hD_det hdet0) hD_det
  let U : Matrix Idx Idx (RatFunc K) := P.submatrix eIdx.symm id
  let A' : Matrix Idx Idx (Reg0 K) := A.submatrix eIdx.symm eIdx.symm
  have hscaled' : U * M * Uᵀ = A'.map (Reg0 K).subtype := by
    ext x y
    have h1 : (U * M * Uᵀ) x y = (P * M * Pᵀ) (eIdx.symm x) (eIdx.symm y) := by
      simp only [U, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
    rw [h1, hscaled]; rfl
  have hA'_det0 : (A'.map eval0).det ≠ 0 := by
    have hEq : A'.map eval0 = (A.map eval0).reindex eIdx eIdx := rfl
    rw [hEq, Matrix.det_reindex_self]; exact hA_det0
  exact det_ne_zero_of_scaled_reg0 M U Uᵀ A' hscaled' hA'_det0

/-- The `(t + 1) × (t + 1)` odd limit matrix `K(w, E)` (columns `E 0, ..., E (t-1)` plus shifted column `E c_star * w_q`). -/
noncomputable def Kmat {R K : Type*} [Fintype R] [DecidableEq R] [Field K]
    (w : R → K) {t : ℕ} (E : Fin t → R → ZMod 2) (c_star : Fin t) :
    Matrix (Fin (t + 1)) (Fin t ⊕ Unit) K :=
  Matrix.of fun i col =>
    match col with
    | Sum.inl c => ∑ q : R, tourEntry (K := K) (E c q) * lagWt w q * w q ^ i.1
    | Sum.inr _ => ∑ q : R, tourEntry (K := K) (E c_star q) * lagWt w q * w q ^ (i.1 + 1)

/-- Square version of `Kmat` with distinguished column `c_star : Fin t`. -/
noncomputable def KmatSq {R K : Type*} [Fintype R] [DecidableEq R] [Field K]
    (w : R → K) {t : ℕ} (E : Fin t → R → ZMod 2) (c_star : Fin t) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) K :=
  let e : (Fin t ⊕ Unit) ≃ Fin (t + 1) :=
    { toFun := fun
        | Sum.inl c => c.castSucc
        | Sum.inr () => Fin.last t
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := fun
        | Sum.inl c => by simp
        | Sum.inr () => by simp
      right_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp }
  (Kmat w E c_star).reindex (Equiv.refl _) e

/-- **Lemma 3 (Odd `w_r → ∞` Limit `odd_final_wr_infty`):**
When `d = t`, `k = t`, and `ind c_star = indMu` (with `ind c r = 0`), specializing `w r = eps0⁻¹`,
`w q = C0 (w0 q)` gives `(oddGenBorderedMat ...).det = (det L_odd)^2 ≠ 0` whenever `(KmatSq w0 E c_star).det ≠ 0`! -/
theorem odd_final_wr_infty {V K : Type} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    (L : Tournament V) (r : V) {t : ℕ} (c_star : Fin t)
    (ind : Fin t → V → ZMod 2) (hind : ∀ c, ind c r = 0)
    (w0 : {v : V // v ≠ r} → K) (hw0 : Function.Injective w0)
    (hK : (KmatSq w0 (fun c (q : {v : V // v ≠ r}) => ind c q.1) c_star).det ≠ 0) :
    ∃ w : V → RatFunc K, Function.Injective w ∧
      (oddGenBorderedMat L w t t r ind (ind c_star)).det ≠ 0 := by
  let R := {v : V // v ≠ r}
  let w : V → RatFunc K := fun v => if hv : v = r then (eps0 (K := K) : RatFunc K)⁻¹ else C0 (w0 ⟨v, hv⟩)
  have hw_inj : Function.Injective w := by
    intro x y hxy
    by_cases hxr : x = r <;> by_cases hyr : y = r
    · rw [hxr, hyr]
    · simp only [w, hxr, hyr, ↓reduceDIte] at hxy
      have h1 : (eps0 * C0 (w0 ⟨y, hyr⟩) : Reg0 K) = 1 := Subtype.ext (by
        change (eps0 (K := K) : RatFunc K) * C0 (w0 ⟨y, hyr⟩) = 1
        rw [← hxy, mul_inv_cancel₀ eps0_ne_zero])
      have := congrArg eval0 h1; simp at this
    · simp only [w, hxr, hyr, ↓reduceDIte] at hxy
      have h1 : (eps0 * C0 (w0 ⟨x, hxr⟩) : Reg0 K) = 1 := Subtype.ext (by
        change (eps0 (K := K) : RatFunc K) * C0 (w0 ⟨x, hxr⟩) = 1
        rw [hxy, mul_inv_cancel₀ eps0_ne_zero])
      have := congrArg eval0 h1; simp at this
    · simp only [w, hxr, hyr, ↓reduceDIte] at hxy
      have hev := congrArg eval0 (Subtype.ext hxy : (C0 (w0 ⟨x, hxr⟩) : Reg0 K) = C0 (w0 ⟨y, hyr⟩))
      simp only [eval0_C0] at hev
      exact congrArg Subtype.val (hw0 hev)
  refine ⟨w, hw_inj, ?_⟩
  -- Step 1: In char 2, `det [[box1, B], [Bᵀ, 0]] = (det B)^2` for square `B := oddBorderBlock`!
  let eCol : (Fin t ⊕ Unit) ≃ Fin (t + 1) :=
    { toFun := fun | Sum.inl c => c.castSucc | Sum.inr () => Fin.last t
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := fun | Sum.inl _ => by simp | Sum.inr () => by simp
      right_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp }
  let B : Matrix (Fin (t + 1)) (Fin (t + 1)) (RatFunc K) :=
    (oddBorderBlock w t t r ind (ind c_star)).reindex (Equiv.refl _) eCol
  have hdet_sq : (oddGenBorderedMat L w t t r ind (ind c_star)).det = B.det * B.det := by
    let eAll : (Fin (t + 1) ⊕ (Fin t ⊕ Unit)) ≃ (Fin (t + 1) ⊕ Fin (t + 1)) :=
      Equiv.sumCongr (Equiv.refl _) eCol
    have hre : (oddGenBorderedMat L w t t r ind (ind c_star)).reindex eAll eAll =
        Matrix.fromBlocks (box1 L w t) B Bᵀ 0 := by
      ext x y
      cases x <;> cases y <;> simp [oddGenBorderedMat, B, eAll, Matrix.reindex_apply, Matrix.submatrix_apply]
    have h1 := Matrix.det_reindex_self eAll (oddGenBorderedMat L w t t r ind (ind c_star))
    rw [← h1, hre]
    have hswap : (Matrix.fromBlocks (box1 L w t) B Bᵀ 0).submatrix (Equiv.sumComm _ _) id =
        Matrix.fromBlocks Bᵀ 0 (box1 L w t) B := by
      ext x y; cases x <;> cases y <;> rfl
    have hdet_sw : ((Matrix.fromBlocks (box1 L w t) B Bᵀ 0).submatrix (Equiv.sumComm _ _) id).det =
        (Matrix.fromBlocks (box1 L w t) B Bᵀ 0).det := by
      rw [Matrix.det_permute]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.sumComm (Fin (t + 1)) (Fin (t + 1)))) with h1' | hm1'
      · rw [h1']; simp
      · rw [hm1']; simp [char2_neg_eq]
    rw [← hdet_sw, hswap, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose]
  rw [hdet_sq]
  -- Step 2: Show `B.det ≠ 0` by right-multiplying `oddBorderBlock` by `V` (`Col c ↦ eps0^2 Col c`, `Col () ↦ Col () + eps0 * Col c_star`)!
  suffices hB_ne : B.det ≠ 0 from mul_ne_zero hB_ne hB_ne
  -- Key Lagrange identity on `V = R ∪ {r}`: `(w q.1 + w r) * lagWt w q.1 = C0 (lagWt w0 q)`!
  have hlag : ∀ q : R, (w q.1 + w r) * lagWt w q.1 = (C0 (lagWt w0 q) : RatFunc K) := fun q => by
    unfold lagWt
    have hr_mem : r ∈ (Finset.univ : Finset V).erase q.1 := Finset.mem_erase.mpr ⟨q.2.symm, Finset.mem_univ r⟩
    rw [← Finset.mul_prod_erase _ _ hr_mem, mul_inv, char2_sub_eq_add, ← mul_assoc,
      mul_inv_cancel₀ (by rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr fun h => q.2 (hw_inj h)), one_mul,
      C0_val, map_inv₀, map_prod]
    congr 1
    refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
      (fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun v hv => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
      (fun v hv => by have hva : v ≠ r := (Finset.mem_erase.mp hv).1; simp [w, q.2, hva, C0_val])
  have hterm_ell : ∀ q : R, (eps0 (K := K) : RatFunc K) ^ 2 * (lagWt w q.1 * (w q.1 + w r) ^ 3) =
      ((C0 (lagWt w0 q) * (eps0 ^ 2 * C0 (w0 q) ^ 2 + 1) : Reg0 K) : RatFunc K) := fun q => by
    have hsq : (w q.1 + w r) ^ 2 = (C0 (w0 q) : RatFunc K) ^ 2 + ((eps0 (K := K) : RatFunc K) ^ 2)⁻¹ := by
      rw [char2_add_sq]; simp only [w, q.2, ↓reduceDIte, inv_pow]; rfl
    calc
      (eps0 (K := K) : RatFunc K) ^ 2 * (lagWt w q.1 * (w q.1 + w r) ^ 3)
        = (eps0 (K := K) : RatFunc K) ^ 2 * (((w q.1 + w r) * lagWt w q.1) * (w q.1 + w r) ^ 2) := by ring
      _ = (eps0 (K := K) : RatFunc K) ^ 2 * ((C0 (lagWt w0 q) : RatFunc K) *
            ((C0 (w0 q) : RatFunc K) ^ 2 + ((eps0 (K := K) : RatFunc K) ^ 2)⁻¹)) := by rw [hlag q, hsq]
      _ = (C0 (lagWt w0 q) : RatFunc K) * ((eps0 (K := K) : RatFunc K) ^ 2 * (C0 (w0 q) : RatFunc K) ^ 2 +
            (eps0 (K := K) : RatFunc K) ^ 2 * ((eps0 (K := K) : RatFunc K) ^ 2)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 eps0_ne_zero)]; simp
  have hterm_mu : ∀ q : R,
      lagWt w q.1 * (w q.1 + w r) ^ 2 + (eps0 (K := K) : RatFunc K) * (lagWt w q.1 * (w q.1 + w r) ^ 3) =
      ((C0 (lagWt w0 q) * C0 (w0 q) * (eps0 * C0 (w0 q) + 1) : Reg0 K) : RatFunc K) := fun q => by
    have hwr : w r = (eps0 (K := K) : RatFunc K)⁻¹ := by simp [w]
    have hwq : w q.1 = (C0 (w0 q) : RatFunc K) := by simp [w, q.2]
    have h1 : 1 + (eps0 (K := K) : RatFunc K) * (w q.1 + w r) = (eps0 (K := K) : RatFunc K) * (C0 (w0 q) : RatFunc K) := by
      rw [hwr, hwq, mul_add, mul_inv_cancel₀ eps0_ne_zero]
      rw [add_comm ((eps0 (K := K) : RatFunc K) * C0 (w0 q)), ← add_assoc, char2_add_self, zero_add]
    calc
      lagWt w q.1 * (w q.1 + w r) ^ 2 + (eps0 (K := K) : RatFunc K) * (lagWt w q.1 * (w q.1 + w r) ^ 3)
        = ((w q.1 + w r) * lagWt w q.1) * (w q.1 + w r) * (1 + (eps0 (K := K) : RatFunc K) * (w q.1 + w r)) := by ring
      _ = (C0 (lagWt w0 q) : RatFunc K) * ((C0 (w0 q) : RatFunc K) + (eps0 (K := K) : RatFunc K)⁻¹) *
            ((eps0 (K := K) : RatFunc K) * C0 (w0 q)) := by rw [hlag q, h1, hwr, hwq]
      _ = (C0 (lagWt w0 q) : RatFunc K) * C0 (w0 q) *
            ((eps0 (K := K) : RatFunc K) * C0 (w0 q) + (eps0 (K := K) : RatFunc K) * (eps0 (K := K) : RatFunc K)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ eps0_ne_zero]; simp
  let V_mat : Matrix (Fin (t + 1)) (Fin (t + 1)) (RatFunc K) := Matrix.of fun a b =>
    if b = Fin.last t then (if a = Fin.last t then 1 else if a = c_star.castSucc then (eps0 (K := K) : RatFunc K) else 0)
    else (if a = b then (eps0 (K := K) : RatFunc K) ^ 2 else 0)
  let A_mat : Matrix (Fin (t + 1)) (Fin (t + 1)) (Reg0 K) := Matrix.of fun i j =>
    match eCol.symm j with
    | Sum.inl c =>
        ∑ q : R, C0 (tourEntry (K := K) (ind c q.1)) * (C0 (lagWt w0 q) * (eps0 ^ 2 * C0 (w0 q) ^ 2 + 1)) * C0 (w0 q) ^ i.1
    | Sum.inr () =>
        ∑ q : R, C0 (tourEntry (K := K) (ind c_star q.1)) * (C0 (lagWt w0 q) * C0 (w0 q) * (eps0 * C0 (w0 q) + 1)) * C0 (w0 q) ^ i.1
  have hscaled : (1 : Matrix _ _ (RatFunc K)) * B * V_mat = A_mat.map (Reg0 K).subtype := by
    rw [Matrix.one_mul]
    ext i j
    rw [Matrix.map_apply, Subring.coe_subtype]
    have hteC : ∀ b : ZMod 2, (C0 (tourEntry (K := K) b) : RatFunc K) = tourEntry (K := RatFunc K) b :=
      fun b => by rw [C0_val, tourEntry_map]
    refine Fin.lastCases ?_ (fun c => ?_) j
    · -- `j = Fin.last t`:
      have hBV : (B * V_mat) i (Fin.last t) = B i (Fin.last t) + (eps0 (K := K) : RatFunc K) * B i c_star.castSucc := by
        rw [Matrix.mul_apply]
        have hpair : ∀ a : Fin (t + 1), B i a * V_mat a (Fin.last t) =
            (if a = Fin.last t then B i (Fin.last t) else 0) +
            (if a = c_star.castSucc then (eps0 (K := K) : RatFunc K) * B i c_star.castSucc else 0) := fun a => by
          have hne : Fin.last t ≠ c_star.castSucc := (Fin.castSucc_ne_last c_star).symm
          simp only [V_mat, Matrix.of_apply, ↓reduceIte]
          by_cases h1 : a = Fin.last t
          · subst h1; simp [hne]
          · by_cases h2 : a = c_star.castSucc
            · subst h2; simp [h1, mul_comm]
            · simp [h1, h2]
        simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hBV]
      simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        oddBorderBlock, Matrix.of_apply, eCol, Equiv.coe_fn_symm_mk, Fin.lastCases_last,
        Fin.lastCases_castSucc, A_mat, AddSubmonoidClass.coe_finsetSum,
        Subring.coe_mul, SubmonoidClass.coe_pow, hteC]
      rw [sum_split_a r, sum_split_a r]
      simp only [hind c_star, tourEntry_zero, zero_mul, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by
        have htm := hterm_mu q; simp only [Subring.coe_mul] at htm
        rw [← htm]; simp only [w, q.2, ↓reduceDIte]; ring
    · -- `j = c.castSucc`:
      have hBV : (B * V_mat) i c.castSucc = (eps0 (K := K) : RatFunc K) ^ 2 * B i c.castSucc := by
        rw [Matrix.mul_apply, Finset.sum_eq_single c.castSucc]
        · simp [V_mat, Fin.castSucc_ne_last c, mul_comm]
        · intro a _ hne; simp [V_mat, Fin.castSucc_ne_last c, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hBV]
      simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        oddBorderBlock, Matrix.of_apply, eCol, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
        A_mat, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
        SubmonoidClass.coe_pow, hteC]
      rw [sum_split_a r]
      simp only [hind c, tourEntry_zero, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by
        have htl := hterm_ell q; simp only [Subring.coe_mul] at htl
        rw [← htl]; simp only [w, q.2, ↓reduceDIte]; ring
  have hA_ev : A_mat.map eval0 = (Kmat w0 (fun c (q : R) => ind c q.1) c_star).reindex (Equiv.refl _) eCol := by
    ext i j
    refine Fin.lastCases ?_ (fun c => ?_) j
    · simp only [Matrix.map_apply, A_mat, Matrix.of_apply, eCol, Equiv.coe_fn_symm_mk, Fin.lastCases_last,
        map_sum, map_mul, map_pow, map_add, eval0_C0, eval0_eps0, zero_mul, zero_add, map_one, mul_one,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Kmat]
      refine Finset.sum_congr rfl fun q _ => by rw [pow_succ]; ring
    · simp only [Matrix.map_apply, A_mat, Matrix.of_apply, eCol, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
        map_sum, map_mul, map_pow, map_add, eval0_C0, eval0_eps0, zero_pow (by decide : 2 ≠ 0),
        zero_mul, zero_add, map_one, mul_one, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Kmat]; rfl
  have hA_det0 : (A_mat.map eval0).det ≠ 0 := by
    rw [hA_ev]; exact hK
  exact det_ne_zero_of_scaled_reg0 B 1 V_mat A_mat hscaled hA_det0

/-- Invariance of `(oddGenBorderedMat ...).det` under vertex equivalence `eV : V₁ ≃ V₂` and
column index equivalence `eK : Fin k₁ ≃ Fin k₂`. -/
lemma oddGenBorderedMat_det_congr {V₁ V₂ K : Type}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Field K] [CharP K 2]
    (eV : V₁ ≃ V₂) {d k₁ k₂ : ℕ} (eK : Fin k₁ ≃ Fin k₂)
    (L₁ : Tournament V₁) (L₂ : Tournament V₂)
    (hL : ∀ p q : V₁, L₁.adj p q = L₂.adj (eV p) (eV q))
    (w₂ : V₂ → K)
    (r₁ : V₁) (r₂ : V₂) (hr : eV r₁ = r₂)
    (ind₁ : Fin k₁ → V₁ → ZMod 2) (ind₂ : Fin k₂ → V₂ → ZMod 2)
    (hind : ∀ (c : Fin k₁) (q : V₁), ind₁ c q = ind₂ (eK c) (eV q))
    (indMu₁ : V₁ → ZMod 2) (indMu₂ : V₂ → ZMod 2)
    (hindMu : ∀ q : V₁, indMu₁ q = indMu₂ (eV q)) :
    (oddGenBorderedMat L₁ (w₂ ∘ eV) d k₁ r₁ ind₁ indMu₁).det =
    (oddGenBorderedMat L₂ w₂ d k₂ r₂ ind₂ indMu₂).det := by
  let eIdx : (Fin (d + 1) ⊕ (Fin k₁ ⊕ Unit)) ≃ (Fin (d + 1) ⊕ (Fin k₂ ⊕ Unit)) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr eK (Equiv.refl _))
  have hre : (oddGenBorderedMat L₁ (w₂ ∘ eV) d k₁ r₁ ind₁ indMu₁).reindex eIdx eIdx =
      oddGenBorderedMat L₂ w₂ d k₂ r₂ ind₂ indMu₂ := by
    ext x y
    have hbox : ∀ i j : Fin (d + 1), box1 L₁ (w₂ ∘ eV) d i j = box1 L₂ w₂ d i j := fun i j => by
      simp only [box1, Matrix.of_apply]
      rw [← Equiv.sum_comp eV]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Equiv.sum_comp eV]
      refine Finset.sum_congr rfl fun q _ => by
        rw [lagWt_reindex eV w₂ p, lagWt_reindex eV w₂ q, hL p q]; rfl
    have hbor : ∀ (i : Fin (d + 1)) (s : Fin k₂ ⊕ Unit),
        oddBorderBlock (w₂ ∘ eV) d k₁ r₁ ind₁ indMu₁ i ((Equiv.sumCongr eK (Equiv.refl _)).symm s) =
        oddBorderBlock w₂ d k₂ r₂ ind₂ indMu₂ i s := fun i s => by
      cases s with
      | inl c =>
        simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, oddBorderBlock, Matrix.of_apply]
        rw [← Equiv.sum_comp eV]
        refine Finset.sum_congr rfl fun q _ => by
          rw [lagWt_reindex eV w₂ q, hind (eK.symm c) q, Equiv.apply_symm_apply]
          dsimp only [Function.comp_apply]; rw [hr]
      | inr _ =>
        simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply,
          oddBorderBlock, Matrix.of_apply]
        rw [← Equiv.sum_comp eV]
        refine Finset.sum_congr rfl fun q _ => by
          rw [lagWt_reindex eV w₂ q, hindMu q]
          dsimp only [Function.comp_apply]; rw [hr]
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eIdx, Equiv.sumCongr_symm,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_symm, Equiv.refl_apply,
          oddGenBorderedMat, Matrix.fromBlocks_apply₁₁]
        exact hbox i j
      | inr sy =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eIdx, Equiv.sumCongr_symm,
          Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply,
          oddGenBorderedMat, Matrix.fromBlocks_apply₁₂]
        exact hbor i sy
    | inr sx =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eIdx, Equiv.sumCongr_symm,
          Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply,
          oddGenBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]
        exact hbor j sx
      | inr sy =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eIdx, Equiv.sumCongr_symm,
          Equiv.sumCongr_apply, Sum.map_inr, oddGenBorderedMat, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  rw [← hre, Matrix.det_reindex_self]

/-- Multi-step odd same-target coalescing: sequentially coalesces `m` distinct vertices
`a 0, …, a (m - 1)` (all disjoint from `r`) into `r`, reducing `(d, k)` to `(d - m, m + k)`
while preserving `indMu`. -/
theorem oddGenBordered_multi_coalesce_aux : ∀ (m : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (L : Tournament V) (r : V) (d k : ℕ) (_hd : m ≤ d)
    (ind : Fin k → V → ZMod 2) (indMu : V → ZMod 2)
    (a : Fin m → V) (_ha_inj : Function.Injective a) (har : ∀ i : Fin m, a i ≠ r),
    (∃ (K0 : Type) (_ : Field K0) (_ : CharP K0 2)
        (w0 : {v : V // ∀ i : Fin m, v ≠ a i} → K0),
      Function.Injective w0 ∧
      (oddGenBorderedMat (inducedTournament L (fun v => ∀ i : Fin m, v ≠ a i)) w0 (d - m) (m + k)
        ⟨r, fun i => (har i).symm⟩
        (Fin.addCases
          (fun i q => if q.1 = r then 0 else L.adj q.1 (a i) + L.adj q.1 r)
          (fun c q => ind c q.1))
        (fun q => indMu q.1)).det ≠ 0) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : V → K),
      Function.Injective w ∧ (oddGenBorderedMat L w d k r ind indMu).det ≠ 0
  | 0, V, _, _, L, r, d, k, _, ind, indMu, a, _, har => by
    rintro ⟨K0, _, _, w0, hw0, hdet0⟩
    let eV : V ≃ {v : V // ∀ i : Fin 0, v ≠ a i} :=
      { toFun := fun v => ⟨v, fun i => i.elim0⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl }
    refine ⟨K0, inferInstance, inferInstance, w0 ∘ eV, hw0.comp eV.injective, ?_⟩
    have hEq := oddGenBorderedMat_det_congr eV (d := d) (finCongr (zero_add k).symm)
      L (inducedTournament L (fun v => ∀ i : Fin 0, v ≠ a i)) (fun _ _ => rfl) w0
      r ⟨r, fun i => (har i).symm⟩ rfl
      ind (Fin.addCases (fun i q => if q.1 = r then 0 else L.adj q.1 (a i) + L.adj q.1 r) (fun c q => ind c q.1))
      (fun c q => by
        have hidx : finCongr (zero_add k).symm c = Fin.natAdd 0 c := Fin.ext (by simp)
        rw [hidx, Fin.addCases_right]; rfl)
      indMu (fun q => indMu q.1) (fun _ => rfl)
    simpa only [Nat.sub_zero] using hEq.symm ▸ hdet0
  | m + 1, V, _, _, L, r, d, k, hd, ind, indMu, a, ha_inj, har => by
    rintro ⟨K0, _, _, w0, hw0, hdet0⟩
    let a0 : V := a 0
    have ha0r : a0 ≠ r := har 0
    let V1 := {v : V // v ≠ a0}
    let L1 : Tournament V1 := inducedTournament L (fun v => v ≠ a0)
    let r1 : V1 := ⟨r, ha0r.symm⟩
    let a_tail : Fin m → V1 := fun i => ⟨a i.succ, fun h => Fin.succ_ne_zero i (ha_inj h)⟩
    have ha_tail_inj : Function.Injective a_tail := fun i j h =>
      Fin.succ_injective _ (ha_inj (congrArg Subtype.val h))
    have ha_tail_r : ∀ i : Fin m, a_tail i ≠ r1 := fun i h => har i.succ (congrArg Subtype.val h)
    let ind1 : Fin (k + 1) → V1 → ZMod 2 :=
      Fin.cons (fun q => if q = r1 then 0 else L.adj q.1 a0 + L.adj q.1 r) (fun c q => ind c q.1)
    let V_rem := {v : V // ∀ i : Fin (m + 1), v ≠ a i}
    let V_rem1 := {v : V1 // ∀ i : Fin m, v ≠ a_tail i}
    let eV : V_rem1 ≃ V_rem :=
      { toFun := fun q => ⟨q.1.1, fun i => Fin.cases q.1.2 (fun j h => q.2 j (Subtype.ext h)) i⟩
        invFun := fun q => ⟨⟨q.1, q.2 0⟩, fun j h => q.2 j.succ (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    -- Reindex `Fin (m + (k + 1)) ≃ Fin ((m + 1) + k)`:
    -- `Fin.addCases` on `V_rem1` has `m` tail columns (`0..m-1`), then `a0` column (`m`), then `k` old columns (`m+1..m+k`).
    -- On `V_rem`, `Fin.addCases` has `a0` at `0`, `m` tail columns at `1..m`, then `k` old columns at `m+1..m+k`.
    let eK : Fin (m + (k + 1)) ≃ Fin ((m + 1) + k) :=
      { toFun := Fin.addCases (fun i => Fin.castAdd k i.succ)
          (Fin.cases (Fin.castAdd k 0) (fun c => Fin.natAdd (m + 1) c))
        invFun := Fin.addCases
          (Fin.cases (Fin.natAdd m 0) (fun i => Fin.castAdd (k + 1) i))
          (fun c => Fin.natAdd m c.succ)
        left_inv := fun x => by
          refine Fin.addCases (fun i => ?_) (fun c => ?_) x
          · simp only [Fin.addCases_left, Fin.cases_succ]
          · refine Fin.cases ?_ (fun c' => ?_) c
            · simp only [Fin.addCases_right, Fin.cases_zero, Fin.addCases_left]
            · simp only [Fin.addCases_right, Fin.cases_succ]
        right_inv := fun x => by
          refine Fin.addCases (fun i => ?_) (fun c => ?_) x
          · refine Fin.cases ?_ (fun i' => ?_) i
            · simp only [Fin.addCases_left, Fin.cases_zero, Fin.addCases_right]
            · simp only [Fin.addCases_left, Fin.cases_succ]
          · simp only [Fin.addCases_right, Fin.cases_succ] }
    have hd_eq : d - 1 - m = d - (m + 1) := by omega
    have hwit1 : ∃ (K1 : Type) (_ : Field K1) (_ : CharP K1 2) (w1 : V_rem1 → K1),
        Function.Injective w1 ∧
        (oddGenBorderedMat (inducedTournament L1 (fun v => ∀ i : Fin m, v ≠ a_tail i)) w1
          (d - 1 - m) (m + (k + 1)) ⟨r1, fun i => (ha_tail_r i).symm⟩
          (Fin.addCases
            (fun i q => if q.1 = r1 then 0 else L1.adj q.1 (a_tail i) + L1.adj q.1 r1)
            (fun c q => ind1 c q.1))
          (fun q => indMu q.1.1)).det ≠ 0 := by
      refine ⟨K0, inferInstance, inferInstance, w0 ∘ eV, hw0.comp eV.injective, ?_⟩
      rw [hd_eq]
      have hEq := oddGenBorderedMat_det_congr eV (d := d - (m + 1)) eK
        (inducedTournament L1 (fun v => ∀ i : Fin m, v ≠ a_tail i))
        (inducedTournament L (fun v => ∀ i : Fin (m + 1), v ≠ a i))
        (fun _ _ => rfl) w0
        ⟨r1, fun i => (ha_tail_r i).symm⟩ ⟨r, fun i => (har i).symm⟩ rfl
        (Fin.addCases
          (fun i q => if q.1 = r1 then 0 else L1.adj q.1 (a_tail i) + L1.adj q.1 r1)
          (fun c q => ind1 c q.1))
        (Fin.addCases
          (fun i q => if q.1 = r then 0 else L.adj q.1 (a i) + L.adj q.1 r)
          (fun c q => ind c q.1))
        (fun c q => by
          refine Fin.addCases (fun i => ?_) (fun c' => ?_) c
          · simp only [Fin.addCases_left, eK, Equiv.coe_fn_mk]
            have hr_iff : (q.1 = r1) ↔ ((eV q).1 = r) := by
              constructor <;> intro h
              · exact congrArg Subtype.val h
              · exact Subtype.ext h
            by_cases hq : q.1 = r1
            · rw [if_pos hq, if_pos (hr_iff.mp hq)]
            · rw [if_neg hq, if_neg (mt hr_iff.mpr hq)]; rfl
          · refine Fin.cases ?_ (fun c'' => ?_) c'
            · simp only [Fin.addCases_right, eK, Equiv.coe_fn_mk, Fin.cases_zero, Fin.addCases_left,
                ind1, Fin.cons_zero]
              have hr_iff : (q.1 = r1) ↔ ((eV q).1 = r) := by
                constructor <;> intro h
                · exact congrArg Subtype.val h
                · exact Subtype.ext h
              by_cases hq : q.1 = r1
              · rw [if_pos hq, if_pos (hr_iff.mp hq)]
              · rw [if_neg hq, if_neg (mt hr_iff.mpr hq)]; rfl
            · simp only [Fin.addCases_right, eK, Equiv.coe_fn_mk, Fin.cases_succ, ind1, Fin.cons_succ]; rfl)
        (fun q => indMu q.1.1) (fun q => indMu q.1) (fun _ => rfl)
      rwa [hEq]
    rcases oddGenBordered_multi_coalesce_aux m L1 r1 (d - 1) (k + 1) (by omega)
        ind1 (fun q => indMu q.1) a_tail ha_tail_inj ha_tail_r hwit1 with
      ⟨K1, _, _, w1, hw1, hdet1⟩
    rcases oddGenBordered_coalesce L ha0r (by omega : 1 ≤ d) ind indMu w1 hw1 hdet1 with
      ⟨w2, hw2, hdet2⟩
    exact ⟨RatFunc K1, inferInstance, inferInstance, w2, hw2, hdet2⟩

end OddCoalescing

/-! ## Section 3: Lemma 5 — Nonvanishing of `KmatSq` under `AffColIndep` + `SplitsB` -/

section Lemma5

open Classical in
/-- The affine column span of `E : Fin t → R → ZMod 2` over `ZMod 2`:
vectors of the form `q ↦ (∑ j, c j * E j q) + α`. -/
def colSpan {R : Type*} {t : ℕ} (E : Fin t → R → ZMod 2) : Set (R → ZMod 2) :=
  { v | ∃ (c : Fin t → ZMod 2) (α : ZMod 2), ∀ q : R, v q = (∑ j : Fin t, c j * E j q) + α }

open Classical in
/-- The set `S(E)` of vertices `p ∈ R` whose indicator `e_p = Pi.single p 1` lies in `colSpan E`. -/
noncomputable def S_set {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (E : Fin t → R → ZMod 2) : Finset R :=
  Finset.univ.filter fun p => Pi.single p (1 : ZMod 2) ∈ colSpan E

open Classical in
/-- The complement `B(E) = R \ S(E)` of vertices whose indicator is NOT in `colSpan E`. -/
noncomputable def B_set {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (E : Fin t → R → ZMod 2) : Finset R :=
  Finset.univ \ S_set E

/-- A vector `v : R → ZMod 2` splits `B(E)` if it attains both `1` and `0` on `B(E)`. -/
def SplitsB {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (E : Fin t → R → ZMod 2) (v : R → ZMod 2) : Prop :=
  (∃ p ∈ B_set E, v p = 1) ∧ (∃ q ∈ B_set E, v q = 0)

lemma mem_S_set_iff {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (E : Fin t → R → ZMod 2) (p : R) :
    p ∈ S_set E ↔ Pi.single p (1 : ZMod 2) ∈ colSpan E := by
  simp [S_set]

lemma mem_B_set_iff {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (E : Fin t → R → ZMod 2) (p : R) :
    p ∈ B_set E ↔ Pi.single p (1 : ZMod 2) ∉ colSpan E := by
  simp [B_set, S_set]

lemma colSpan_zero {R : Type*} {t : ℕ} (E : Fin t → R → ZMod 2) :
    (0 : R → ZMod 2) ∈ colSpan E :=
  ⟨0, 0, fun _ => by simp⟩

lemma colSpan_const {R : Type*} {t : ℕ} (E : Fin t → R → ZMod 2) (α : ZMod 2) :
    (fun _ : R => α) ∈ colSpan E :=
  ⟨0, α, fun _ => by simp⟩

lemma colSpan_col {R : Type*} {t : ℕ} (E : Fin t → R → ZMod 2) (j : Fin t) :
    E j ∈ colSpan E :=
  ⟨Pi.single j 1, 0, fun q => by
    rw [add_zero, Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ j) h⟩

lemma colSpan_add {R : Type*} {t : ℕ} (E : Fin t → R → ZMod 2) {u v : R → ZMod 2}
    (hu : u ∈ colSpan E) (hv : v ∈ colSpan E) : u + v ∈ colSpan E := by
  rcases hu with ⟨c₁, α₁, hu⟩
  rcases hv with ⟨c₂, α₂, hv⟩
  refine ⟨c₁ + c₂, α₁ + α₂, fun q => ?_⟩
  simp only [Pi.add_apply, hu q, hv q, add_mul, Finset.sum_add_distrib]
  ring

lemma colSpan_smul {R : Type*} {t : ℕ} (E : Fin t → R → ZMod 2) (a : ZMod 2) {u : R → ZMod 2}
    (hu : u ∈ colSpan E) : (fun q => a * u q) ∈ colSpan E := by
  rcases hu with ⟨c, α, hu⟩
  refine ⟨fun j => a * c j, a * α, fun q => ?_⟩
  simp only [hu q, mul_add, Finset.mul_sum, mul_assoc]

lemma colSpan_finset_sum {R ι : Type*} {t : ℕ} (E : Fin t → R → ZMod 2)
    (s : Finset ι) (f : ι → R → ZMod 2) (hf : ∀ i ∈ s, f i ∈ colSpan E) :
    (∑ i ∈ s, f i) ∈ colSpan E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using colSpan_zero E
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact colSpan_add E (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Key structural lemma:** If `v ∈ colSpan E` splits `B(E)`, then BOTH sides
`{p ∈ B(E) | v p = 1}` and `{p ∈ B(E) | v p = 0}` have cardinality at least `2`. -/
lemma card_B_side_ge_two {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (E : Fin t → R → ZMod 2) {v : R → ZMod 2}
    (hv : v ∈ colSpan E) (hsp : SplitsB E v) (b : ZMod 2) :
    2 ≤ ((B_set E).filter fun p => v p = b).card := by
  let Bb := (B_set E).filter fun p => v p = b
  have hne : Bb.Nonempty := by
    have hb : b = 0 ∨ b = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b
    rcases hb with rfl | rfl
    · rcases hsp.2 with ⟨q, hqB, hq0⟩
      exact ⟨q, Finset.mem_filter.mpr ⟨hqB, hq0⟩⟩
    · rcases hsp.1 with ⟨p, hpB, hp1⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hpB, hp1⟩⟩
  by_contra hlt
  change ¬ 2 ≤ Bb.card at hlt
  have hcard1 : Bb.card = 1 := by
    have hpos : 1 ≤ Bb.card := Finset.one_le_card.mpr hne
    omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨p₀, hBb⟩
  have hp₀_mem : p₀ ∈ Bb := hBb ▸ Finset.mem_singleton_self p₀
  have hp₀B : p₀ ∈ B_set E := (Finset.mem_filter.mp hp₀_mem).1
  have hp₀v : v p₀ = b := (Finset.mem_filter.mp hp₀_mem).2
  -- Build `u = v + (b + 1) • 1 ∈ colSpan E`, then kill its values on `S_set E` to get `e_{p₀} ∈ colSpan E`!
  let u : R → ZMod 2 := v + fun _ => b + 1
  have hu : u ∈ colSpan E := colSpan_add E hv (colSpan_const E (b + 1))
  let w_vec : R → ZMod 2 := u + ∑ x ∈ S_set E, (fun q => u x * Pi.single (M := fun _ => ZMod 2) x (1 : ZMod 2) q)
  have hw : w_vec ∈ colSpan E :=
    colSpan_add E hu (colSpan_finset_sum E (S_set E) _ fun x hx =>
      colSpan_smul E (u x) ((mem_S_set_iff E x).mp hx))
  have hw_eq : w_vec = Pi.single p₀ (1 : ZMod 2) := by
    funext q
    simp only [w_vec, Pi.add_apply, Finset.sum_apply]
    have hsum_q : (∑ x ∈ S_set E, u x * Pi.single (M := fun _ => ZMod 2) x (1 : ZMod 2) q) =
        if q ∈ S_set E then u q else 0 := by
      by_cases hqS : q ∈ S_set E
      · rw [if_pos hqS, Finset.sum_eq_single q]
        · simp
        · intro x _ hxq; simp [Pi.single_eq_of_ne (Ne.symm hxq)]
        · intro h; exact absurd hqS h
      · rw [if_neg hqS]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxq : q ≠ x := fun h => hqS (h ▸ hx)
        simp [Pi.single_eq_of_ne hxq]
    rw [hsum_q]
    by_cases hqS : q ∈ S_set E
    · rw [if_pos hqS]
      have hqp₀ : q ≠ p₀ := fun h => by
        subst h; exact (Finset.mem_sdiff.mp hp₀B).2 hqS
      rw [Pi.single_eq_of_ne hqp₀]
      exact char2_add_self (u q)
    · rw [if_neg hqS, add_zero]
      have hqB : q ∈ B_set E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqS⟩
      by_cases hqp₀ : q = p₀
      · subst hqp₀
        simp only [u, Pi.add_apply, hp₀v, Pi.single_eq_same]
        have hz : ∀ x : ZMod 2, x + (x + 1) = 1 := by decide
        exact hz b
      · rw [Pi.single_eq_of_ne hqp₀]
        have hqv : v q ≠ b := fun h => hqp₀ (Finset.mem_singleton.mp (hBb ▸ Finset.mem_filter.mpr ⟨hqB, h⟩))
        simp only [u, Pi.add_apply]
        have hz : ∀ x y : ZMod 2, x ≠ y → x + (y + 1) = 0 := by decide
        exact hz (v q) b hqv
  rw [hw_eq] at hw
  exact (mem_B_set_iff E p₀).mp hp₀B hw

/-- Right-column-operation invariance of `KmatSq w E 0` under any `ZMod 2` matrix `M` with
`M.det = 1` that fixes column `0` (`M j 0 = δ_{j, 0}`), so `E' 0 = E 0` and the `μ`-column is unchanged. -/
lemma KmatSq_col_mul_det {R K : Type*} [Fintype R] [DecidableEq R] [Field K] [CharP K 2]
    (w : R → K) {t : ℕ} (ht : 0 < t) (E : Fin t → R → ZMod 2)
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (hM : M.det = 1)
    (hM0 : ∀ j : Fin t, M j ⟨0, ht⟩ = if j = ⟨0, ht⟩ then 1 else 0) :
    (KmatSq w (fun c q => ∑ j : Fin t, M j c * E j q) ⟨0, ht⟩).det =
    (KmatSq w E ⟨0, ht⟩).det := by
  let E' : Fin t → R → ZMod 2 := fun c q => ∑ j : Fin t, M j c * E j q
  have hE'0 : ∀ q : R, E' ⟨0, ht⟩ q = E ⟨0, ht⟩ q := fun q => by
    simp only [E', hM0]
    rw [Finset.sum_eq_single ⟨0, ht⟩]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let φ : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have hφ : ∀ x : ZMod 2, tourEntry (K := K) x = φ x := fun x => by
    have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hz2 x with rfl | rfl <;> simp [tourEntry]
  let MK : Matrix (Fin t) (Fin t) K := M.map (tourEntry (K := K))
  have hMK_det : MK.det = 1 := by
    have hmap : MK = φ.mapMatrix M := by ext i j; exact hφ (M i j)
    rw [hmap, ← RingHom.map_det, hM, map_one]
  let eCol : (Fin t ⊕ Unit) ≃ Fin (t + 1) :=
    { toFun := fun | Sum.inl c => c.castSucc | Sum.inr () => Fin.last t
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := fun | Sum.inl _ => by simp | Sum.inr () => by simp
      right_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp }
  let Mext : Matrix (Fin (t + 1)) (Fin (t + 1)) K :=
    (Matrix.fromBlocks MK 0 0 (1 : Matrix Unit Unit K)).reindex eCol eCol
  have hMext_det : Mext.det = 1 := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, hMK_det, Matrix.det_one, mul_one]
  have hmul : KmatSq w E' ⟨0, ht⟩ = KmatSq w E ⟨0, ht⟩ * Mext := by
    ext i j
    rw [Matrix.mul_apply]
    refine Fin.lastCases ?_ (fun c => ?_) j
    · -- `j = Fin.last t`:
      rw [Finset.sum_eq_single (Fin.last t)]
      · simp only [Mext, Matrix.reindex_apply, Matrix.submatrix_apply, eCol, Equiv.coe_fn_symm_mk,
          Fin.lastCases_last, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, mul_one,
          KmatSq, Kmat, Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply, hE'0]
      · intro a _ hne
        refine Fin.lastCases (fun h => absurd rfl h) (fun ca _ => ?_) a hne
        simp only [Mext, Matrix.reindex_apply, Matrix.submatrix_apply, eCol, Equiv.coe_fn_symm_mk,
          Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- `j = c.castSucc`:
      rw [Fin.sum_univ_castSucc]
      have hlast : KmatSq w E ⟨0, ht⟩ i (Fin.last t) * Mext (Fin.last t) c.castSucc = 0 := by
        simp only [Mext, Matrix.reindex_apply, Matrix.submatrix_apply, eCol, Equiv.coe_fn_symm_mk,
          Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero]
      rw [hlast, add_zero]
      simp only [KmatSq, Kmat, Mext, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, eCol, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
        Matrix.fromBlocks_apply₁₁, Matrix.of_apply, MK, Matrix.map_apply]
      have hE'te : ∀ q : R, tourEntry (K := K) (E' c q) =
          ∑ k : Fin t, tourEntry (K := K) (E k q) * tourEntry (K := K) (M k c) := fun q => by
        simp only [E', hφ, map_sum, map_mul, mul_comm]
      calc
        (∑ q : R, tourEntry (K := K) (E' c q) * lagWt w q * w q ^ i.1)
          = ∑ q : R, ∑ k : Fin t, tourEntry (K := K) (E k q) * tourEntry (K := K) (M k c) * lagWt w q * w q ^ i.1 :=
            Finset.sum_congr rfl fun q _ => by rw [hE'te q, Finset.sum_mul, Finset.sum_mul]
        _ = ∑ k : Fin t, ∑ q : R, tourEntry (K := K) (E k q) * tourEntry (K := K) (M k c) * lagWt w q * w q ^ i.1 :=
            Finset.sum_comm
        _ = ∑ k : Fin t, (∑ q : R, tourEntry (K := K) (E k q) * lagWt w q * w q ^ i.1) * tourEntry (K := K) (M k c) :=
            Finset.sum_congr rfl fun k _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
  rw [hmul, Matrix.det_mul, hMext_det, mul_one]

/-- Base case `t = 1` of Lemma 5: for `E : Fin 1 → R → ZMod 2` with `SplitsB E (E 0)`,
there exists a char-2 field `K` and injective `w : R → K` with `(KmatSq w E 0).det ≠ 0`. -/
lemma det_Kmat_base {R : Type} [Fintype R] [DecidableEq R]
    (E : Fin 1 → R → ZMod 2) (hsp : SplitsB E (E 0)) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R → K),
      Function.Injective w ∧ (KmatSq w E 0).det ≠ 0 := by
  -- Both `B₁ = {p ∈ B | E 0 p = 1}` and `B₀ = {p ∈ B | E 0 p = 0}` have card ≥ 2!
  have hB1 := card_B_side_ge_two E (colSpan_col E 0) hsp 1
  have hB0 := card_B_side_ge_two E (colSpan_col E 0) hsp 0
  rcases Finset.one_lt_card.mp (by omega : 1 < ((B_set E).filter fun p => E 0 p = 1).card) with
    ⟨a, ha, q1, hq1, haq1⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < ((B_set E).filter fun p => E 0 p = 0).card) with
    ⟨c, hc, d, hd, hcd⟩
  have ha1 : E 0 a = 1 := (Finset.mem_filter.mp ha).2
  have hq1_1 : E 0 q1 = 1 := (Finset.mem_filter.mp hq1).2
  have hc0 : E 0 c = 0 := (Finset.mem_filter.mp hc).2
  have hd0 : E 0 d = 0 := (Finset.mem_filter.mp hd).2
  have hac : a ≠ c := fun h => by rw [h, hc0] at ha1; exact absurd ha1 (by decide)
  have hq1d : q1 ≠ d := fun h => by rw [h, hd0] at hq1_1; exact absurd hq1_1 (by decide)
  have hq1a : q1 ≠ a := haq1.symm
  have hda : d ≠ a := fun h => by rw [h, ha1] at hd0; exact absurd hd0 (by decide)
  have hca : c ≠ a := hac.symm
  -- Step 1: On `R' = {v : R // v ≠ a}`, construct `K1, w1 : R' → K1` injective such that
  -- `∑_{q ∈ R'} E 0 q * lagWt w1 q * (w1 q + w1 c') ≠ 0` by coalescing `q1' → d'`!
  let R' := {v : R // v ≠ a}
  let c' : R' := ⟨c, hca⟩
  let q1' : R' := ⟨q1, hq1a⟩
  let d' : R' := ⟨d, hda⟩
  have hq1d' : q1' ≠ d' := fun h => hq1d (congrArg Subtype.val h)
  let R'' := {v : R' // v ≠ q1'}
  let d'' : R'' := ⟨d', hq1d'.symm⟩
  have hc_ne_q1' : c' ≠ q1' := fun h => by
    have : c = q1 := congrArg Subtype.val h
    rw [this, hq1_1] at hc0; exact absurd hc0 (by decide)
  let c'' : R'' := ⟨c', hc_ne_q1'⟩
  have hdc'' : d'' ≠ c'' := fun h => hcd (congrArg (fun x : R'' => x.1.1) h).symm
  -- Start with generic nodes on `R''` over `K0 = GenField (Fintype.card R'') (ZMod 2)`:
  let n'' := Fintype.card R''
  let K0 := GenField n'' (ZMod 2)
  have : CharP K0 2 := charP_genField_zmod2 n''
  let eR'' : R'' ≃ Fin n'' := Fintype.equivFin R''
  let w0 : R'' → K0 := genNodes n'' (ZMod 2) ∘ eR''
  have hw0 : Function.Injective w0 := (genNodes_injective n'' (ZMod 2)).comp eR''.injective
  -- Coalesce `q1' → d'` on `R'` to get `w1 : R' → RatFunc K0`:
  let K1 := RatFunc K0
  let w1 : R' → K1 := coalNodes hq1d' w0
  let w1R : R' → Reg0 K0 := coalNodesReg0 hq1d' w0
  have hw1_inj : Function.Injective w1 := coalNodes_injective hq1d' hw0
  have hsum1_ne : (∑ q : R', tourEntry (K := K1) (E 0 q.1) * lagWt w1 q * (w1 q + w1 c')) ≠ 0 := by
    let Sreg : Reg0 K0 :=
      ∑ q : R', C0 (tourEntry (K := K0) (E 0 q.1)) * epsLagAllReg0 hq1d' hw0 q * (w1R q + w1R c')
    have hSreg_val : (Sreg : K1) =
        (eps0 (K := K0) : K1) * ∑ q : R', tourEntry (K := K1) (E 0 q.1) * lagWt w1 q * (w1 q + w1 c') := by
      have hteC : ∀ b : ZMod 2, (C0 (tourEntry (K := K0) b) : K1) = tourEntry (K := K1) b :=
        fun b => by rw [C0_val, tourEntry_map]
      have hw1R : ∀ q : R', (w1R q : K1) = w1 q := fun _ => rfl
      rw [Finset.mul_sum]
      simp only [Sreg, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Subring.coe_add,
        hteC, epsLagAllReg0_val, hw1R]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hSreg_ev : eval0 Sreg = lagWt w0 d'' * (w0 d'' + w0 c'') := by
      simp only [Sreg, map_sum, map_mul, map_add, eval0_C0, eval0_epsLagAllReg0]
      rw [Finset.sum_eq_single q1']
      · have hq1_ev : eval0 (w1R q1') = w0 d'' := by simp [w1R, coalNodesReg0_a, d'']
        have hc_ev : eval0 (w1R c') = w0 c'' := by
          have := eval0_coalNodesReg0_sub hq1d' w0 c''
          simpa [w1R, c''] using this
        simp only [q1', d'', hq1_1, tourEntry_one, one_mul, true_or, ↓reduceIte, hq1_ev, hc_ev]
      · intro q _ hq_ne
        by_cases hqd : q = d'
        · subst hqd; simp [d', hd0, tourEntry_zero]
        · have hnot : ¬ (q = q1' ∨ q = d') := by tauto
          simp [hnot]
      · intro h; exact absurd (Finset.mem_univ q1') h
    have hSreg_ev_ne : eval0 Sreg ≠ 0 := by
      rw [hSreg_ev]
      refine mul_ne_zero (lagWt_ne_zero hw0 d'') ?_
      rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr fun h => hdc'' (hw0 h)
    intro h0
    rw [h0, mul_zero] at hSreg_val
    have hS0 : Sreg = 0 := Subtype.ext hSreg_val
    rw [hS0, map_zero] at hSreg_ev_ne
    exact hSreg_ev_ne rfl
  -- Step 2: Coalesce `a → c` on `R` using `w1 : R' → K1` to get `w : R → RatFunc K1` with `(KmatSq w E 0).det ≠ 0`!
  let K2 := RatFunc K1
  let w : R → K2 := coalNodes hac w1
  let wR : R → Reg0 K1 := coalNodesReg0 hac w1
  have hw_inj : Function.Injective w := coalNodes_injective hac hw1_inj
  refine ⟨K2, inferInstance, inferInstance, w, hw_inj, ?_⟩
  -- Compute `2 × 2` determinant of `KmatSq w E 0` explicitly: `s0 * s2 + s1^2`!
  let s : ℕ → K2 := fun m => ∑ q : R, tourEntry (K := K2) (E 0 q) * lagWt w q * w q ^ m
  have hdet_eq : (KmatSq w E 0).det = s 0 * s 2 + s 1 * s 1 := by
    rw [Matrix.det_fin_two]
    have h00 : KmatSq w E 0 0 0 = s 0 := by
      have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
      rw [h0]
      simp only [KmatSq, Kmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Matrix.of_apply,
        Fin.val_castSucc, Fin.val_zero, s]
    have h11 : KmatSq w E 0 1 1 = s 2 := by
      have h1 : (1 : Fin 2) = Fin.last 1 := rfl
      rw [h1]
      simp only [KmatSq, Kmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.coe_fn_symm_mk, Fin.lastCases_last, Matrix.of_apply,
        Fin.val_last, s]
    have h01 : KmatSq w E 0 0 1 = s 1 := by
      have h1 : (1 : Fin 2) = Fin.last 1 := rfl
      rw [h1]
      simp only [KmatSq, Kmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.coe_fn_symm_mk, Fin.lastCases_last, Matrix.of_apply,
        Fin.val_zero, zero_add, s]
    have h10 : KmatSq w E 0 1 0 = s 1 := by
      have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
      rw [h0]
      simp only [KmatSq, Kmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Matrix.of_apply,
        Fin.val_one, s]
    rw [h00, h11, h01, h10, char2_sub_eq_add]
  -- Express `eps * (s 0 * s 2 + s 1^2)` as a `Reg0 K1` element!
  let u : K1 := w1 c'
  let C : K1 := lagWt w1 c'
  have hCne : C ≠ 0 := lagWt_ne_zero hw1_inj c'
  -- Since `E 0 a = 1` and `E 0 c = 0`:
  -- `s m = lagWt w a * (C0 u)^m + R_m` where `R_m = ∑_{q ∈ R' \ {c'}} E 0 q * lagOtherReg0 q * w1 q ^ m ∈ Reg0 K1`!
  let Rreg : ℕ → Reg0 K1 := fun m =>
    ∑ q : R', if hqc : q = c' then 0
      else C0 (tourEntry (K := K1) (E 0 q.1)) * lagOtherReg0 hac hw1_inj q hqc * C0 (w1 q) ^ m
  have hs_eq : ∀ m : ℕ, (eps0 (K := K1) : K2) * s m =
      ((C0 C * C0 u ^ m + eps0 * Rreg m : Reg0 K1) : K2) := fun m => by
    have hteC : ∀ b : ZMod 2, (C0 (tourEntry (K := K1) b) : K2) = tourEntry (K := K2) b :=
      fun b => by rw [C0_val, tourEntry_map]
    simp only [s, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, Rreg,
      AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    rw [sum_split_a a]
    have ha_term : (eps0 (K := K1) : K2) * (tourEntry (K := K2) (E 0 a) * lagWt w a * w a ^ m) =
        (C0 C : K2) * (C0 u : K2) ^ m := by
      have hwa : w a = (C0 u : K2) := by simp [w, coalNodes, coalNodesReg0_a, u, c']
      have hepa : (eps0 (K := K1) : K2) * lagWt w a = (C0 C : K2) := (epsLagA_val hac w1).symm
      rw [ha1, tourEntry_one, one_mul, hwa, ← mul_assoc, hepa]
    rw [ha_term]; congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hqc : q = c'
    · subst hqc; simp [c', hc0, tourEntry_zero]
    · simp only [dif_neg hqc, Subring.coe_mul, SubmonoidClass.coe_pow, hteC,
        lagOtherReg0_val hac hw1_inj q hqc]
      have hwq : w q.1 = (C0 (w1 q) : K2) := by
        change (coalNodesReg0 hac w1 q.1 : K2) = _
        rw [coalNodesReg0_other hac w1 q.2 (fun h => hqc (Subtype.ext h))]
      rw [hwq]
  -- Now `eps0^2 * det = (eps0 * s 0) * (eps0 * s 2) + (eps0 * s 1)^2`
  -- `= eps0 * (C0 C * (Rreg 2 + C0 u ^ 2 * Rreg 0) + eps0 * (Rreg 0 * Rreg 2 + Rreg 1 ^ 2))`!
  let Dreg : Reg0 K1 :=
    C0 C * (Rreg 2 + C0 u ^ 2 * Rreg 0) + eps0 * (Rreg 0 * Rreg 2 + Rreg 1 ^ 2)
  have hDreg_val : (Dreg : K2) = (eps0 (K := K1) : K2) * (KmatSq w E 0).det := by
    have hmul_eps : (eps0 (K := K1) : K2) * (Dreg : K2) =
        (eps0 (K := K1) : K2) * ((eps0 (K := K1) : K2) * (KmatSq w E 0).det) := by
      rw [hdet_eq]
      have h2 : (eps0 (K := K1) : K2) * ((eps0 (K := K1) : K2) * (s 0 * s 2 + s 1 * s 1)) =
          ((eps0 (K := K1) : K2) * s 0) * ((eps0 (K := K1) : K2) * s 2) +
          ((eps0 (K := K1) : K2) * s 1) * ((eps0 (K := K1) : K2) * s 1) := by ring
      rw [h2, hs_eq 0, hs_eq 1, hs_eq 2]
      simp only [Dreg, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, pow_zero, pow_one, mul_one]
      have hcc : (C0 C : K2) * (C0 C : K2) * (C0 u : K2) ^ 2 +
          (C0 C : K2) * (C0 C : K2) * (C0 u : K2) ^ 2 = 0 := char2_add_self _
      have hmid : (C0 C : K2) * (C0 u : K2) * (eps0 (K := K1) : K2) * (Rreg 1 : K2) +
          (C0 C : K2) * (C0 u : K2) * (eps0 (K := K1) : K2) * (Rreg 1 : K2) = 0 := char2_add_self _
      have hexp : ((C0 C : K2) + (eps0 (K := K1) : K2) * (Rreg 0 : K2)) *
            ((C0 C : K2) * (C0 u : K2) ^ 2 + (eps0 (K := K1) : K2) * (Rreg 2 : K2)) +
          ((C0 C : K2) * (C0 u : K2) + (eps0 (K := K1) : K2) * (Rreg 1 : K2)) *
            ((C0 C : K2) * (C0 u : K2) + (eps0 (K := K1) : K2) * (Rreg 1 : K2)) =
          ((C0 C : K2) * (C0 C : K2) * (C0 u : K2) ^ 2 + (C0 C : K2) * (C0 C : K2) * (C0 u : K2) ^ 2) +
          ((C0 C : K2) * (C0 u : K2) * (eps0 (K := K1) : K2) * (Rreg 1 : K2) +
            (C0 C : K2) * (C0 u : K2) * (eps0 (K := K1) : K2) * (Rreg 1 : K2)) +
          (eps0 (K := K1) : K2) * ((C0 C : K2) * ((Rreg 2 : K2) + (C0 u : K2) ^ 2 * (Rreg 0 : K2)) +
            (eps0 (K := K1) : K2) * ((Rreg 0 : K2) * (Rreg 2 : K2) + (Rreg 1 : K2) ^ 2)) := by ring
      rw [hexp, hcc, hmid, zero_add, zero_add]
    exact mul_left_cancel₀ eps0_ne_zero hmul_eps
  have hDreg_ev : eval0 Dreg = C * ∑ q : R', tourEntry (K := K1) (E 0 q.1) * lagWt w1 q * (w1 q + w1 c') := by
    simp only [Dreg, map_add, map_mul, map_pow, eval0_C0, eval0_eps0, zero_mul, add_zero,
      Rreg, map_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hqc : q = c'
    · subst hqc; simp [c', hc0, tourEntry_zero]
    · simp only [dif_neg hqc, map_mul, map_pow, eval0_C0, pow_zero, mul_one]
      have hprod : (w1 q + u) * eval0 (lagOtherReg0 hac hw1_inj q hqc) = lagWt w1 q := by
        have hsh : shiftedLagReg0 hac hw1_inj q =
            (coalNodesReg0 hac w1 q.1 + C0 u) * lagOtherReg0 hac hw1_inj q hqc := by
          unfold shiftedLagReg0; rw [dif_neg hqc]
        have hev := congrArg eval0 hsh
        rw [eval0_shiftedLagReg0, map_mul, map_add, eval0_coalNodesReg0_sub hac w1 q, eval0_C0] at hev
        exact hev.symm
      have hsq : w1 q ^ 2 + u ^ 2 = (w1 q + u) * (w1 q + u) := by
        rw [← sq, char2_add_sq]
      calc
        C * (tourEntry (K := K1) (E 0 q.1) * eval0 (lagOtherReg0 hac hw1_inj q hqc) * w1 q ^ 2 +
            u ^ 2 * (tourEntry (K := K1) (E 0 q.1) * eval0 (lagOtherReg0 hac hw1_inj q hqc)))
          = C * (tourEntry (K := K1) (E 0 q.1) * (eval0 (lagOtherReg0 hac hw1_inj q hqc) * (w1 q ^ 2 + u ^ 2))) := by ring
        _ = C * (tourEntry (K := K1) (E 0 q.1) * (((w1 q + u) * eval0 (lagOtherReg0 hac hw1_inj q hqc)) * (w1 q + u))) := by
            rw [hsq]; ring
        _ = C * (tourEntry (K := K1) (E 0 q.1) * (lagWt w1 q * (w1 q + w1 c'))) := by rw [hprod]
        _ = _ := by ring
  intro h0
  rw [h0, mul_zero] at hDreg_val
  have hD0 : Dreg = 0 := Subtype.ext hDreg_val
  have hev0 : eval0 Dreg = 0 := by rw [hD0, map_zero]
  rw [hDreg_ev] at hev0
  exact mul_ne_zero hCne hsum1_ne hev0

/-- Single coalescing reduction step for `KmatSq` when `t = t' + 2`:
given distinct `a, b ∈ R` with `E 1 a ≠ E 1 b` and `E j a = E j b` for all `j ≠ 1`,
coalescing `a → b` reduces `(KmatSq w E 0).det ≠ 0` to `(KmatSq w0 E' 0).det ≠ 0`
on `R' = {v : R // v ≠ a}` with column `1` dropped. -/
lemma det_Kmat_coalesce_step {R K : Type} [Fintype R] [DecidableEq R] [Field K] [CharP K 2]
    {t' : ℕ} (E : Fin (t' + 2) → R → ZMod 2)
    (a b : R) (hab : a ≠ b)
    (h1 : E ⟨1, by omega⟩ a ≠ E ⟨1, by omega⟩ b)
    (hother : ∀ j : Fin (t' + 2), j ≠ ⟨1, by omega⟩ → E j a = E j b)
    (w0 : {v : R // v ≠ a} → K) (hw0 : Function.Injective w0)
    (hdet0 : (KmatSq w0 (fun (c : Fin (t' + 1)) (q : {v : R // v ≠ a}) =>
        E (Fin.cases (0 : Fin (t' + 2)) (fun c' => c'.succ.succ) c) q.1) 0).det ≠ 0) :
    ∃ w : R → RatFunc K, Function.Injective w ∧ (KmatSq w E 0).det ≠ 0 := by
  let R' := {v : R // v ≠ a}
  let b' : R' := ⟨b, hab.symm⟩
  let u : K := w0 b'
  let C : K := lagWt w0 b'
  have hCne : C ≠ 0 := lagWt_ne_zero hw0 b'
  let w : R → RatFunc K := coalNodes hab w0
  let wR : R → Reg0 K := coalNodesReg0 hab w0
  have hw_inj : Function.Injective w := coalNodes_injective hab hw0
  refine ⟨w, hw_inj, ?_⟩
  let M : Matrix (Fin (t' + 3)) (Fin (t' + 3)) (RatFunc K) := KmatSq w E 0
  -- Left row-operation matrix `P`: row 0 scaled by `eps0`, row `i'.succ` replaced by `row i'.succ + u * row i'.castSucc`!
  let P : Matrix (Fin (t' + 3)) (Fin (t' + 3)) (RatFunc K) := Matrix.of fun x y =>
    Fin.cases (if y = 0 then (eps0 (K := K) : RatFunc K) else 0)
      (fun i' => if y = i'.succ then 1 else if y = i'.castSucc then (C0 u : RatFunc K) else 0) x
  let skip1 : Fin (t' + 1) → Fin (t' + 2) := Fin.cases 0 (fun c' => c'.succ.succ)
  let E' : Fin (t' + 1) → R' → ZMod 2 := fun c q => E (skip1 c) q.1
  let eCol : (Fin (t' + 2) ⊕ Unit) ≃ Fin (t' + 3) :=
    { toFun := fun | Sum.inl c => c.castSucc | Sum.inr () => Fin.last (t' + 2)
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := fun | Sum.inl _ => by simp | Sum.inr () => by simp
      right_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp }
  let A : Matrix (Fin (t' + 3)) (Fin (t' + 3)) (Reg0 K) := Matrix.of fun x y =>
    Fin.cases
      (Fin.lastCases
        (∑ q : R, C0 (tourEntry (K := K) (E 0 q)) * epsLagAllReg0 hab hw0 q * wR q)
        (fun c => ∑ q : R, C0 (tourEntry (K := K) (E c q)) * epsLagAllReg0 hab hw0 q) y)
      (fun i' =>
        Fin.lastCases
          (∑ q : R', C0 (tourEntry (K := K) (E 0 q.1)) * shiftedLagReg0 hab hw0 q * wR q.1 ^ (i'.1 + 1))
          (fun c => ∑ q : R', C0 (tourEntry (K := K) (E c q.1)) * shiftedLagReg0 hab hw0 q * wR q.1 ^ i'.1) y)
      x
  have hteC : ∀ x : ZMod 2, (C0 (tourEntry (K := K) x) : RatFunc K) = tourEntry (K := RatFunc K) x :=
    fun x => by rw [C0_val, tourEntry_map]
  have hwR_val : ∀ q : R, (wR q : RatFunc K) = w q := fun _ => rfl
  have hwa_u : w a + (C0 u : RatFunc K) = 0 := by
    have hwa : w a = (C0 u : RatFunc K) := by simp [w, coalNodes, coalNodesReg0_a, u, b']
    rw [hwa]; exact char2_add_self _
  have hscaled : P * M * 1 = A.map (Reg0 K).subtype := by
    rw [Matrix.mul_one]
    ext x y
    rw [Matrix.map_apply, Subring.coe_subtype, Matrix.mul_apply]
    refine Fin.cases ?_ (fun i' => ?_) x
    · -- Row `0`: `(P * M) 0 y = eps0 * M 0 y`!
      rw [Finset.sum_eq_single (0 : Fin (t' + 3))]
      · simp only [P, Matrix.of_apply, Fin.cases_zero, ↓reduceIte]
        refine Fin.lastCases ?_ (fun c => ?_) y
        · simp only [M, KmatSq, Kmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
            Equiv.refl_apply, Equiv.coe_fn_symm_mk, Matrix.of_apply, Fin.lastCases_last, Fin.val_zero, zero_add, pow_one,
            A, Fin.cases_zero, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, hteC,
            epsLagAllReg0_val, hwR_val, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        · simp only [M, KmatSq, Kmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
            Equiv.refl_apply, Equiv.coe_fn_symm_mk, Matrix.of_apply, Fin.lastCases_castSucc, Fin.val_zero, pow_zero, mul_one,
            A, Fin.cases_zero, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, hteC,
            epsLagAllReg0_val, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      · intro k _ hne; simp [P, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- Row `i'.succ`: `(P * M) i'.succ y = M i'.succ y + C0 u * M i'.castSucc y`!
      have hpair : ∀ k : Fin (t' + 3), P i'.succ k * M k y =
          (if k = i'.succ then M i'.succ y else 0) +
          (if k = i'.castSucc then (C0 u : RatFunc K) * M i'.castSucc y else 0) := fun k => by
        have hne : i'.succ ≠ i'.castSucc := by intro h; have := congrArg Fin.val h; simp at this
        simp only [P, Matrix.of_apply, Fin.cases_succ]
        by_cases h1' : k = i'.succ
        · subst h1'; simp [hne]
        · by_cases h2' : k = i'.castSucc
          · subst h2'; simp [h1']
          · simp [h1', h2']
      simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      refine Fin.lastCases ?_ (fun c => ?_) y
      · simp only [M, KmatSq, Kmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
          Equiv.refl_apply, Equiv.coe_fn_symm_mk, Matrix.of_apply, Fin.lastCases_last, Fin.val_succ, Fin.val_castSucc,
          A, Fin.cases_succ, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow,
          hteC, shiftedLagReg0_val, hwR_val]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, sum_split_a a]
        have ha0 : tourEntry (K := RatFunc K) (E 0 a) * lagWt w a * w a ^ (i'.1 + 1 + 1) +
            C0 u * (tourEntry (E 0 a) * lagWt w a * w a ^ (i'.1 + 1)) = 0 := by
          have : ∀ x : RatFunc K, x * w a ^ (i'.1 + 1 + 1) + C0 u * (x * w a ^ (i'.1 + 1)) =
              x * (w a + C0 u) * w a ^ (i'.1 + 1) := fun x => by rw [pow_succ]; ring
          rw [this, hwa_u]; ring
        rw [ha0, zero_add]
        refine Finset.sum_congr rfl fun q _ => by
          change _ = tourEntry (E 0 q.1) * ((w q.1 + C0 u) * lagWt w q.1) * w q.1 ^ (i'.1 + 1)
          rw [pow_succ]; ring
      · simp only [M, KmatSq, Kmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
          Equiv.refl_apply, Equiv.coe_fn_symm_mk, Matrix.of_apply, Fin.lastCases_castSucc, Fin.val_succ, Fin.val_castSucc,
          A, Fin.cases_succ, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow,
          hteC, shiftedLagReg0_val, hwR_val]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, sum_split_a a]
        have ha0 : tourEntry (K := RatFunc K) (E c a) * lagWt w a * w a ^ (i'.1 + 1) +
            C0 u * (tourEntry (E c a) * lagWt w a * w a ^ i'.1) = 0 := by
          have : ∀ x : RatFunc K, x * w a ^ (i'.1 + 1) + C0 u * (x * w a ^ i'.1) =
              x * (w a + C0 u) * w a ^ i'.1 := fun x => by rw [pow_succ]; ring
          rw [this, hwa_u]; ring
        rw [ha0, zero_add]
        refine Finset.sum_congr rfl fun q _ => by
          change _ = tourEntry (E c q.1) * ((w q.1 + C0 u) * lagWt w q.1) * w q.1 ^ i'.1
          rw [pow_succ]; ring
  -- Evaluate `A.map eval0` and expand along Row 0!
  let col1 : Fin (t' + 3) := ⟨1, by omega⟩
  have hrow0 : ∀ j : Fin (t' + 3), (A.map eval0) 0 j = if j = col1 then C else 0 := fun j => by
    simp only [Matrix.map_apply, A, Matrix.of_apply, Fin.cases_zero]
    refine Fin.lastCases ?_ (fun c => ?_) j
    · have hne : Fin.last (t' + 2) ≠ col1 := by intro h; have := congrArg Fin.val h; simp [col1] at this
      rw [if_neg hne]
      simp only [Fin.lastCases_last, map_sum, map_mul, eval0_C0, eval0_epsLagAllReg0]
      rw [sum_split_a a, ← Finset.add_sum_erase _ _ (Finset.mem_univ b')]
      have hrest : (∑ q ∈ (Finset.univ : Finset R').erase b',
          tourEntry (K := K) (E 0 q.1) * (if q.1 = a ∨ q.1 = b then C else 0) * eval0 (wR q.1)) = 0 :=
        Finset.sum_eq_zero fun q hq => by
          have hqb : q.1 ≠ b := fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h)
          have hnot : ¬ (q.1 = a ∨ q.1 = b) := fun h => h.elim q.2 hqb
          simp [hnot]
      rw [hrest, add_zero]
      have hwa : eval0 (wR a) = u := by simp [wR, coalNodesReg0_a, u, b']
      have hwb : eval0 (wR b) = u := by simp [wR, coalNodesReg0_r, u, b']
      have hE0 : E 0 a = E 0 b := hother 0 (by intro h; have := congrArg Fin.val h; simp at this)
      simp only [true_or, or_true, ↓reduceIte, b', hwa, hwb, hE0]
      exact char2_add_self _
    · simp only [Fin.lastCases_castSucc, map_sum, map_mul, eval0_C0, eval0_epsLagAllReg0]
      rw [sum_split_a a, ← Finset.add_sum_erase _ _ (Finset.mem_univ b')]
      have hrest : (∑ q ∈ (Finset.univ : Finset R').erase b',
          tourEntry (K := K) (E c q.1) * (if q.1 = a ∨ q.1 = b then C else 0)) = 0 :=
        Finset.sum_eq_zero fun q hq => by
          have hqb : q.1 ≠ b := fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h)
          have hnot : ¬ (q.1 = a ∨ q.1 = b) := fun h => h.elim q.2 hqb
          simp [hnot]
      rw [hrest, add_zero]
      simp only [true_or, or_true, ↓reduceIte, b']
      by_cases hc1 : c = ⟨1, by omega⟩
      · subst hc1
        have heq : (⟨1, by omega⟩ : Fin (t' + 2)).castSucc = col1 := Fin.ext rfl
        rw [if_pos heq]
        have hxor : E ⟨1, by omega⟩ a + E ⟨1, by omega⟩ b = 1 := by
          have hz : ∀ x y : ZMod 2, x ≠ y → x + y = 1 := by decide
          exact hz _ _ h1
        rw [← add_mul, ← tourEntry_add, hxor, tourEntry_one, one_mul]
      · have hne : c.castSucc ≠ col1 := fun h => hc1 (Fin.ext (by simpa [col1] using congrArg Fin.val h))
        rw [if_neg hne, hother c hc1]
        exact char2_add_self _
  have hsub : (A.map eval0).submatrix Fin.succ col1.succAbove = KmatSq w0 E' 0 := by
    ext i' j'
    simp only [Matrix.submatrix_apply, Matrix.map_apply, A, Matrix.of_apply, Fin.cases_succ,
      KmatSq, Kmat, Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.coe_fn_symm_mk]
    refine Fin.lastCases ?_ (fun c' => ?_) j'
    · have hlast : col1.succAbove (Fin.last (t' + 1)) = Fin.last (t' + 2) := by
        apply Fin.ext
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [col1, Fin.le_def])]
        simp
      rw [hlast]
      simp only [Fin.lastCases_last, map_sum, map_mul, map_pow, eval0_C0, eval0_shiftedLagReg0,
        wR, eval0_coalNodesReg0_sub, E', skip1, Fin.cases_zero]; rfl
    · have hskip : col1.succAbove c'.castSucc = (skip1 c').castSucc := by
        refine Fin.cases ?_ (fun c'' => ?_) c'
        · apply Fin.ext
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [col1])]
          simp [skip1]
        · apply Fin.ext
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [col1, Fin.le_def])]
          simp [skip1]
      rw [hskip]
      simp only [Fin.lastCases_castSucc, map_sum, map_mul, map_pow, eval0_C0, eval0_shiftedLagReg0,
        wR, eval0_coalNodesReg0_sub, E']; rfl
  have hA_det0 : (A.map eval0).det ≠ 0 := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single col1]
    · rw [hrow0 col1, if_pos rfl, hsub]
      simp only [col1, pow_one, one_mul, char2_neg_eq]
      exact mul_ne_zero hCne hdet0
    · intro j _ hne
      rw [hrow0 j, if_neg hne, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ col1) h
  exact det_ne_zero_of_scaled_reg0 M P 1 A hscaled hA_det0

/-- **Lemma 5 (`det_Kmat_ne_zero`):** For every `t ≥ 1`, finite set `R` with `|R| ≥ t + 3`,
and `E : Fin t → R → ZMod 2` satisfying `AffColIndep E` and `SplitsB E (E 0)`,
there exists a field `K` of characteristic `2` and injective `w : R → K` such that
`(KmatSq w E 0).det ≠ 0`. -/
theorem det_Kmat_ne_zero : ∀ (t : ℕ) (ht : 1 ≤ t) {R : Type} [Fintype R] [DecidableEq R]
    (_hcard : t + 3 ≤ Fintype.card R) (E : Fin t → R → ZMod 2),
    AffColIndep E → SplitsB E (E ⟨0, ht⟩) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R → K),
      Function.Injective w ∧ (KmatSq w E ⟨0, ht⟩).det ≠ 0
  | 0, ht, _, _, _, _, _, _, _ => absurd ht (by omega)
  | 1, _, R, _, _, _, E, _, hsp => det_Kmat_base E hsp
  | t' + 2, _, R, _, _, hcard, E, hIndep, hsp => by
    change SplitsB E (E 0) at hsp
    -- Step 1: Find distinct `a, b ∈ R` with `E 0 a = E 0 b`, `∃ j₁ ≠ 0, E j₁ a ≠ E j₁ b`,
    -- AND such that BOTH `B₁ \ {a, b}` and `B₀ \ {a, b}` remain nonempty!
    have hB1 := card_B_side_ge_two E (colSpan_col E 0) hsp 1
    have hB0 := card_B_side_ge_two E (colSpan_col E 0) hsp 0
    have hex_ab : ∃ (a b : R) (j₁ : Fin (t' + 2)),
        a ≠ b ∧ E 0 a = E 0 b ∧ j₁ ≠ 0 ∧ E j₁ a ≠ E j₁ b ∧
        (∃ p ∈ B_set E, p ≠ a ∧ p ≠ b ∧ E 0 p = 1) ∧
        (∃ q ∈ B_set E, q ≠ a ∧ q ≠ b ∧ E 0 q = 0) := by
      by_cases hS : (S_set E).Nonempty
      · -- Case A: `a ∈ S(E)`, `b ∈ B_{E 0 a}`!
        rcases hS with ⟨a, haS⟩
        have hba_card := card_B_side_ge_two E (colSpan_col E 0) hsp (E 0 a)
        rcases Finset.one_lt_card.mp (by omega : 1 < ((B_set E).filter fun p => E 0 p = E 0 a).card) with
          ⟨b, hb, p1, hp1, hbp1⟩
        have hbB : b ∈ B_set E := (Finset.mem_filter.mp hb).1
        have hE0ab : E 0 a = E 0 b := (Finset.mem_filter.mp hb).2.symm
        have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hbB).2 (h ▸ haS)
        -- Since `Pi.single a 1 ∈ colSpan E` and `b ≠ a`, some `j₁ ≠ 0` separates `a` and `b`!
        rcases (mem_S_set_iff E a).mp haS with ⟨c, α, hca⟩
        have hdiff : ∑ j : Fin (t' + 2), c j * (E j a + E j b) ≠ 0 := by
          have ha1 : (∑ j : Fin (t' + 2), c j * E j a) + α = 1 := by
            have := (hca a).symm; simpa using this
          have hb0 : (∑ j : Fin (t' + 2), c j * E j b) + α = 0 := by
            have := (hca b).symm; simpa [Pi.single_eq_of_ne hab.symm] using this
          have hsum : (∑ j : Fin (t' + 2), c j * (E j a + E j b)) = 1 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have := congrArg₂ (· + ·) ha1 hb0
            have hz : ∀ x y z : ZMod 2, (x + z) + (y + z) = x + y := by decide
            rw [hz] at this; simpa using this
          rw [hsum]; decide
        have hexj : ∃ j₁ : Fin (t' + 2), E j₁ a ≠ E j₁ b := by
          by_contra hall
          apply hdiff
          refine Finset.sum_eq_zero fun j _ => ?_
          have hj : E j a = E j b := by_contra fun hne => hall ⟨j, hne⟩
          rw [hj, char2_add_self, mul_zero]
        rcases hexj with ⟨j₁, hj₁⟩
        have hj₁0 : j₁ ≠ 0 := fun h => hj₁ (h ▸ hE0ab)
        -- Find survivors on both sides of `B(E)`:
        have hsur1 : ∃ p ∈ B_set E, p ≠ a ∧ p ≠ b ∧ E 0 p = 1 := by
          have h01 : E 0 a = 0 ∨ E 0 a = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (E 0 a)
          rcases h01 with ha0 | ha1'
          · rcases hsp.1 with ⟨p, hpB, hp1'⟩
            exact ⟨p, hpB, fun h => (Finset.mem_sdiff.mp hpB).2 (h ▸ haS),
              fun h => by rw [h, ← hE0ab, ha0] at hp1'; exact absurd hp1' (by decide), hp1'⟩
          · have hp1B : p1 ∈ B_set E := (Finset.mem_filter.mp hp1).1
            exact ⟨p1, hp1B, fun h => (Finset.mem_sdiff.mp hp1B).2 (h ▸ haS), hbp1.symm,
              (Finset.mem_filter.mp hp1).2.trans ha1'⟩
        have hsur0 : ∃ q ∈ B_set E, q ≠ a ∧ q ≠ b ∧ E 0 q = 0 := by
          have h01 : E 0 a = 0 ∨ E 0 a = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (E 0 a)
          rcases h01 with ha0 | ha1'
          · have hp1B : p1 ∈ B_set E := (Finset.mem_filter.mp hp1).1
            exact ⟨p1, hp1B, fun h => (Finset.mem_sdiff.mp hp1B).2 (h ▸ haS), hbp1.symm,
              (Finset.mem_filter.mp hp1).2.trans ha0⟩
          · rcases hsp.2 with ⟨q, hqB, hq0'⟩
            exact ⟨q, hqB, fun h => (Finset.mem_sdiff.mp hqB).2 (h ▸ haS),
              fun h => by rw [h, ← hE0ab, ha1'] at hq0'; exact absurd hq0' (by decide), hq0'⟩
        exact ⟨a, b, j₁, hab, hE0ab, hj₁0, hj₁, hsur1, hsur0⟩
      · -- Case B: `S(E) = ∅`, so `B(E) = univ` and `|B_0| + |B_1| = |R| ≥ t' + 5 ≥ 5`!
        rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hBuniv : B_set E = Finset.univ := by simp [B_set, hS]
        let B1 := (B_set E).filter fun p => E 0 p = 1
        let B0 := (B_set E).filter fun p => E 0 p = 0
        change 2 ≤ B1.card at hB1
        change 2 ≤ B0.card at hB0
        have hsum_card : B0.card + B1.card = Fintype.card R := by
          have hdisj : Disjoint B0 B1 := Finset.disjoint_filter.mpr fun p _ h0 h1 => by
            rw [h0] at h1; exact absurd h1 (by decide)
          have hunion : B0 ∪ B1 = Finset.univ := by
            ext p; simp only [B0, B1, hBuniv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]
            have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
            exact hz (E 0 p)
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        -- Helper: if `3 ≤ |B_side|` and `∃ a b ∈ B_side, E j₁ a ≠ E j₁ b`, we are immediately done!
        have hfrom_side : ∀ (side : ZMod 2),
            3 ≤ ((B_set E).filter fun p => E 0 p = side).card →
            (∃ a ∈ (B_set E).filter fun p => E 0 p = side,
             ∃ b ∈ (B_set E).filter fun p => E 0 p = side,
             ∃ j₁ : Fin (t' + 2), E j₁ a ≠ E j₁ b) →
            ∃ (a b : R) (j₁ : Fin (t' + 2)),
              a ≠ b ∧ E 0 a = E 0 b ∧ j₁ ≠ 0 ∧ E j₁ a ≠ E j₁ b ∧
              (∃ p ∈ B_set E, p ≠ a ∧ p ≠ b ∧ E 0 p = 1) ∧
              (∃ q ∈ B_set E, q ≠ a ∧ q ≠ b ∧ E 0 q = 0) := by
          intro side h3 ⟨a, ha, b, hb, j₁, hj₁⟩
          have hab : a ≠ b := fun h => hj₁ (h ▸ rfl)
          have hE0ab : E 0 a = E 0 b := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
          have hj₁0 : j₁ ≠ 0 := fun h => hj₁ (h ▸ hE0ab)
          -- Since `|B_side| ≥ 3`, pick a 3rd vertex `r ∈ B_side \ {a, b}`!
          have hex3 : ∃ r ∈ (B_set E).filter fun p => E 0 p = side, r ≠ a ∧ r ≠ b := by
            have hcard_er : 1 ≤ (((B_set E).filter fun p => E 0 p = side) \ {a, b}).card := by
              have hle : ({a, b} : Finset R).card ≤ 2 := Finset.card_le_two
              have := Finset.le_card_sdiff {a, b} ((B_set E).filter fun p => E 0 p = side)
              omega
            rcases Finset.card_pos.mp (by omega : 0 < (((B_set E).filter fun p => E 0 p = side) \ {a, b}).card) with ⟨r, hr⟩
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            exact ⟨r, hr.1, hr.2.1, hr.2.2⟩
          rcases hex3 with ⟨r, hr, hra, hrb⟩
          have hrB : r ∈ B_set E := (Finset.mem_filter.mp hr).1
          have hr_val : E 0 r = side := (Finset.mem_filter.mp hr).2
          have hside : side = 0 ∨ side = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) side
          rcases hside with rfl | rfl
          · rcases hsp.1 with ⟨p, hpB, hp1⟩
            refine ⟨a, b, j₁, hab, hE0ab, hj₁0, hj₁, ⟨p, hpB, ?_, ?_, hp1⟩, ⟨r, hrB, hra, hrb, hr_val⟩⟩
            · intro h; rw [h, (Finset.mem_filter.mp ha).2] at hp1; exact absurd hp1 (by decide)
            · intro h; rw [h, (Finset.mem_filter.mp hb).2] at hp1; exact absurd hp1 (by decide)
          · rcases hsp.2 with ⟨q, hqB, hq0⟩
            refine ⟨a, b, j₁, hab, hE0ab, hj₁0, hj₁, ⟨r, hrB, hra, hrb, hr_val⟩, ⟨q, hqB, ?_, ?_, hq0⟩⟩
            · intro h; rw [h, (Finset.mem_filter.mp ha).2] at hq0; exact absurd hq0 (by decide)
            · intro h; rw [h, (Finset.mem_filter.mp hb).2] at hq0; exact absurd hq0 (by decide)
        -- If `E 1` varies on some side of size ≥ 3, apply `hfrom_side`!
        by_cases h1_var : 3 ≤ B1.card ∧ ∃ a ∈ B1, ∃ b ∈ B1, E ⟨1, by omega⟩ a ≠ E ⟨1, by omega⟩ b
        · rcases h1_var with ⟨h3, a, ha, b, hb, hne⟩
          exact hfrom_side 1 h3 ⟨a, ha, b, hb, ⟨1, by omega⟩, hne⟩
        by_cases h0_var : 3 ≤ B0.card ∧ ∃ a ∈ B0, ∃ b ∈ B0, E ⟨1, by omega⟩ a ≠ E ⟨1, by omega⟩ b
        · rcases h0_var with ⟨h3, a, ha, b, hb, hne⟩
          exact hfrom_side 0 h3 ⟨a, ha, b, hb, ⟨1, by omega⟩, hne⟩
        -- Otherwise, `E 1` is constant on EVERY side of size ≥ 3! Derive a contradiction!
        exfalso
        have hnot_both_const : ¬ ((∃ γ₀, ∀ p ∈ B0, E ⟨1, by omega⟩ p = γ₀) ∧
            (∃ γ₁, ∀ p ∈ B1, E ⟨1, by omega⟩ p = γ₁)) := by
          rintro ⟨⟨γ₀, hγ₀⟩, ⟨γ₁, hγ₁⟩⟩
          -- Then `E 1 = (γ₁ + γ₀) * E 0 + γ₀`, contradicting `AffColIndep E`!
          let i1' : Fin (t' + 2) := ⟨1, by omega⟩
          let c : Fin (t' + 2) → ZMod 2 := fun j =>
            if j = i1' then 1 else if j = 0 then γ₁ + γ₀ else 0
          have hrel : ∀ q : R, (∑ j : Fin (t' + 2), c j * E j q) + γ₀ = 0 := fun q => by
            have h1ne0 : i1' ≠ 0 := by intro h; simp [i1'] at h
            have hsum : (∑ j : Fin (t' + 2), c j * E j q) =
                E i1' q + (γ₁ + γ₀) * E 0 q := by
              have hpair : ∀ j : Fin (t' + 2), c j * E j q =
                  (if j = i1' then E i1' q else 0) +
                  (if j = 0 then (γ₁ + γ₀) * E 0 q else 0) := fun j => by
                simp only [c]
                by_cases hj1 : j = i1'
                · subst hj1; simp [h1ne0]
                · by_cases hj0 : j = 0
                  · subst hj0; simp [hj1]
                  · simp [hj1, hj0]
              simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp
            rw [hsum]
            have h01 : E 0 q = 0 ∨ E 0 q = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (E 0 q)
            rcases h01 with hq0 | hq1
            · have hqB0 : q ∈ B0 := Finset.mem_filter.mpr ⟨hBuniv.symm ▸ Finset.mem_univ q, hq0⟩
              rw [hq0, mul_zero, add_zero, hγ₀ q hqB0, char2_add_self]
            · have hqB1 : q ∈ B1 := Finset.mem_filter.mpr ⟨hBuniv.symm ▸ Finset.mem_univ q, hq1⟩
              rw [hq1, mul_one, hγ₁ q hqB1]
              have hz : ∀ x y : ZMod 2, x + (x + y) + y = 0 := by decide
              exact hz γ₁ γ₀
          have hc0 := (hIndep c γ₀ hrel).1 i1'
          simp [c] at hc0
        -- Subcase 1: Both `B0.card ≥ 3` and `B1.card ≥ 3`:
        by_cases hB0_3 : 3 ≤ B0.card
        · have hconst0 : ∃ γ₀, ∀ p ∈ B0, E ⟨1, by omega⟩ p = γ₀ := by
            rcases Finset.card_pos.mp (by omega : 0 < B0.card) with ⟨p0, hp0⟩
            refine ⟨E ⟨1, by omega⟩ p0, fun p hp => ?_⟩
            by_contra hne; exact h0_var ⟨hB0_3, p, hp, p0, hp0, hne⟩
          by_cases hB1_3 : 3 ≤ B1.card
          · have hconst1 : ∃ γ₁, ∀ p ∈ B1, E ⟨1, by omega⟩ p = γ₁ := by
              rcases Finset.card_pos.mp (by omega : 0 < B1.card) with ⟨p1, hp1⟩
              refine ⟨E ⟨1, by omega⟩ p1, fun p hp => ?_⟩
              by_contra hne; exact h1_var ⟨hB1_3, p, hp, p1, hp1, hne⟩
            exact hnot_both_const ⟨hconst0, hconst1⟩
          · -- `B1.card = 2`, so `E 1` must vary on `B1 = {x, y}` ⇒ `E 1 + γ₀ • 1 = Pi.single x 1 ∈ colSpan E`!
            have hB1_2 : B1.card = 2 := by omega
            rcases Finset.card_eq_two.mp hB1_2 with ⟨x, y, hxy, hB1xy⟩
            rcases hconst0 with ⟨γ₀, hγ₀⟩
            have hExy : E ⟨1, by omega⟩ x ≠ E ⟨1, by omega⟩ y := by
              intro heq
              apply hnot_both_const
              refine ⟨⟨γ₀, hγ₀⟩, ⟨E ⟨1, by omega⟩ x, fun p hp => ?_⟩⟩
              rw [hB1xy, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl
              · rfl
              · exact heq.symm
            -- Exactly one of `x, y` has `E 1 _ ≠ γ₀`; call it `z`:
            have hex_z : ∃ z ∈ ({x, y} : Finset R), E ⟨1, by omega⟩ z ≠ γ₀ ∧
                ∀ w ∈ ({x, y} : Finset R), w ≠ z → E ⟨1, by omega⟩ w = γ₀ := by
              by_cases hx : E ⟨1, by omega⟩ x = γ₀
              · refine ⟨y, by simp, fun hy => hExy (hx.trans hy.symm), fun w hw hwne => ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact hx
                · exact absurd rfl hwne
              · have hy : E ⟨1, by omega⟩ y = γ₀ := by
                  have hz : ∀ a b c : ZMod 2, a ≠ b → a ≠ c → b = c := by decide
                  exact hz _ _ _ hExy hx
                refine ⟨x, by simp, hx, fun w hw hwne => ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact absurd rfl hwne
                · exact hy
            rcases hex_z with ⟨z, hz, hz_ne, hz_other⟩
            have hsing : Pi.single z (1 : ZMod 2) ∈ colSpan E := by
              have hmem : E ⟨1, by omega⟩ + (fun _ => γ₀) ∈ colSpan E :=
                colSpan_add E (colSpan_col E ⟨1, by omega⟩) (colSpan_const E γ₀)
              have heq : E ⟨1, by omega⟩ + (fun _ => γ₀) = Pi.single z (1 : ZMod 2) := by
                funext q
                simp only [Pi.add_apply]
                by_cases hqz : q = z
                · subst hqz; simp only [Pi.single_eq_same]
                  have hz2 : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
                  exact hz2 _ _ hz_ne
                · rw [Pi.single_eq_of_ne hqz]
                  have hq01 : E 0 q = 0 ∨ E 0 q = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (E 0 q)
                  rcases hq01 with hq0 | hq1
                  · have hqB0 : q ∈ B0 := Finset.mem_filter.mpr ⟨hBuniv.symm ▸ Finset.mem_univ q, hq0⟩
                    rw [hγ₀ q hqB0, char2_add_self]
                  · have hqB1 : q ∈ B1 := Finset.mem_filter.mpr ⟨hBuniv.symm ▸ Finset.mem_univ q, hq1⟩
                    rw [hB1xy] at hqB1
                    rw [hz_other q hqB1 hqz, char2_add_self]
              rwa [← heq]
            have hzS : z ∈ S_set E := (mem_S_set_iff E z).mpr hsing
            rw [hS] at hzS; exact absurd hzS (Finset.notMem_empty z)
        · -- `B0.card = 2`, so `B1.card ≥ 3` (since `B0.card + B1.card = |R| ≥ 5`):
          have hB1_3 : 3 ≤ B1.card := by omega
          have hB0_2 : B0.card = 2 := by omega
          have hconst1 : ∃ γ₁, ∀ p ∈ B1, E ⟨1, by omega⟩ p = γ₁ := by
            rcases Finset.card_pos.mp (by omega : 0 < B1.card) with ⟨p1, hp1⟩
            refine ⟨E ⟨1, by omega⟩ p1, fun p hp => ?_⟩
            by_contra hne; exact h1_var ⟨hB1_3, p, hp, p1, hp1, hne⟩
          rcases Finset.card_eq_two.mp hB0_2 with ⟨x, y, hxy, hB0xy⟩
          rcases hconst1 with ⟨γ₁, hγ₁⟩
          have hExy : E ⟨1, by omega⟩ x ≠ E ⟨1, by omega⟩ y := by
            intro heq
            apply hnot_both_const
            refine ⟨⟨E ⟨1, by omega⟩ x, fun p hp => ?_⟩, ⟨γ₁, hγ₁⟩⟩
            rw [hB0xy, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · rfl
            · exact heq.symm
          have hex_z : ∃ z ∈ ({x, y} : Finset R), E ⟨1, by omega⟩ z ≠ γ₁ ∧
              ∀ w ∈ ({x, y} : Finset R), w ≠ z → E ⟨1, by omega⟩ w = γ₁ := by
            by_cases hx : E ⟨1, by omega⟩ x = γ₁
            · refine ⟨y, by simp, fun hy => hExy (hx.trans hy.symm), fun w hw hwne => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact hx
              · exact absurd rfl hwne
            · have hy : E ⟨1, by omega⟩ y = γ₁ := by
                have hz : ∀ a b c : ZMod 2, a ≠ b → a ≠ c → b = c := by decide
                exact hz _ _ _ hExy hx
              refine ⟨x, by simp, hx, fun w hw hwne => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact absurd rfl hwne
              · exact hy
          rcases hex_z with ⟨z, hz, hz_ne, hz_other⟩
          have hsing : Pi.single z (1 : ZMod 2) ∈ colSpan E := by
            have hmem : E ⟨1, by omega⟩ + (fun _ => γ₁) ∈ colSpan E :=
              colSpan_add E (colSpan_col E ⟨1, by omega⟩) (colSpan_const E γ₁)
            have heq : E ⟨1, by omega⟩ + (fun _ => γ₁) = Pi.single z (1 : ZMod 2) := by
              funext q
              simp only [Pi.add_apply]
              by_cases hqz : q = z
              · subst hqz; simp only [Pi.single_eq_same]
                have hz2 : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
                exact hz2 _ _ hz_ne
              · rw [Pi.single_eq_of_ne hqz]
                have hq01 : E 0 q = 0 ∨ E 0 q = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (E 0 q)
                rcases hq01 with hq0 | hq1
                · have hqB0 : q ∈ B0 := Finset.mem_filter.mpr ⟨hBuniv.symm ▸ Finset.mem_univ q, hq0⟩
                  rw [hB0xy] at hqB0
                  rw [hz_other q hqB0 hqz, char2_add_self]
                · have hqB1 : q ∈ B1 := Finset.mem_filter.mpr ⟨hBuniv.symm ▸ Finset.mem_univ q, hq1⟩
                  rw [hγ₁ q hqB1, char2_add_self]
            rwa [← heq]
          have hzS : z ∈ S_set E := (mem_S_set_iff E z).mpr hsing
          rw [hS] at hzS; exact absurd hzS (Finset.notMem_empty z)
    -- Step 2: Apply invertible `ZMod 2` column operations (fixing col 0!) so `E_op 1 a ≠ E_op 1 b`
    -- and `E_op j a = E_op j b` for all `j ≠ 1`!
    rcases hex_ab with ⟨a, b, j₁, hab, hE0ab, hj₁0, hj₁, ⟨p1, hp1B, hp1a, hp1b, hp1_1⟩, ⟨q0, hq0B, hq0a, hq0b, hq0_0⟩⟩
    let i1 : Fin (t' + 2) := ⟨1, by omega⟩
    have hi1_ne0 : i1 ≠ 0 := by intro h; simp [i1] at h
    -- 2a. Swap `i1` and `j₁` (fixes col `0` since `i1 ≠ 0` and `j₁ ≠ 0`):
    let σ : Equiv.Perm (Fin (t' + 2)) := Equiv.swap i1 j₁
    have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hi1_ne0.symm hj₁0.symm
    let M₁ : Matrix (Fin (t' + 2)) (Fin (t' + 2)) (ZMod 2) := Matrix.of fun i j => if i = σ j then 1 else 0
    have hM₁_sq : M₁ * M₁ = 1 := by
      ext i k
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · have hσi : σ (σ i) = i := Equiv.swap_apply_self i1 j₁ i
        simp only [M₁, Matrix.of_apply, Matrix.one_apply, hσi, ↓reduceIte, one_mul]
        by_cases hik : i = k
        · subst hik; simp
        · have : σ i ≠ σ k := fun h => hik (σ.injective h)
          simp [hik, this]
      · intro j _ hne
        have h1 : i ≠ σ j := fun h => hne (by rw [h, Equiv.swap_apply_self])
        simp [M₁, h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM₁_det : M₁.det = 1 := by
      have hsq : M₁.det * M₁.det = 1 := by rw [← Matrix.det_mul, hM₁_sq, Matrix.det_one]
      have hz : ∀ x : ZMod 2, x * x = 1 → x = 1 := by decide
      exact hz M₁.det hsq
    have hM₁_0 : ∀ i : Fin (t' + 2), M₁ i 0 = if i = 0 then 1 else 0 := fun i => by
      simp [M₁, hσ0]
    let E₁ : Fin (t' + 2) → R → ZMod 2 := fun c q => ∑ i : Fin (t' + 2), M₁ i c * E i q
    have hE₁_eq : ∀ c q, E₁ c q = E (σ c) q := fun c q => by
      simp only [E₁, M₁, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ c)]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hE₁_0 : E₁ 0 a = E₁ 0 b := by simp [hE₁_eq, hσ0, hE0ab]
    have hE₁_1 : E₁ i1 a ≠ E₁ i1 b := by
      simp only [hE₁_eq, σ, Equiv.swap_apply_left]; exact hj₁
    -- 2b. Eliminate differences in all columns `j ≠ i1` via involution `M₂`:
    let M₂ : Matrix (Fin (t' + 2)) (Fin (t' + 2)) (ZMod 2) := Matrix.of fun i j =>
      (if i = j then 1 else 0) + (if i = i1 ∧ j ≠ i1 then E₁ j a + E₁ j b else 0)
    have hM₂_sq : M₂ * M₂ = 1 := by
      ext i k
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hi : i = i1
      · subst hi
        by_cases hk : i1 = k
        · subst hk
          rw [Finset.sum_eq_single i1]
          · simp [M₂]
          · intro j _ hne; simp [M₂, hne, hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hpair : ∀ j : Fin (t' + 2), M₂ i1 j * M₂ j k =
              (if j = i1 then E₁ k a + E₁ k b else 0) +
              (if j = k then E₁ k a + E₁ k b else 0) := fun j => by
            by_cases hj1 : j = i1
            · subst hj1; simp [M₂, hk, Ne.symm hk]
            · by_cases hjk : j = k
              · subst hjk; simp [M₂, hj1, Ne.symm hj1]
              · simp [M₂, hj1, hjk]
          simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [hk, char2_add_self]
      · rw [Finset.sum_eq_single i]
        · simp [M₂, hi]
        · intro j _ hne; simp [M₂, hi, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hM₂_det : M₂.det = 1 := by
      have hsq : M₂.det * M₂.det = 1 := by rw [← Matrix.det_mul, hM₂_sq, Matrix.det_one]
      have hz : ∀ x : ZMod 2, x * x = 1 → x = 1 := by decide
      exact hz M₂.det hsq
    have hM₂_0 : ∀ i : Fin (t' + 2), M₂ i 0 = if i = 0 then 1 else 0 := fun i => by
      simp only [M₂, Matrix.of_apply, hE₁_0, char2_add_self, ite_self, add_zero]
    let E₂ : Fin (t' + 2) → R → ZMod 2 := fun c q => ∑ i : Fin (t' + 2), M₂ i c * E₁ i q
    have hE₂_eq : ∀ c q, E₂ c q = E₁ c q + (if c ≠ i1 then (E₁ c a + E₁ c b) * E₁ i1 q else 0) := fun c q => by
      simp only [E₂, M₂, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
      have hs1 : (∑ i : Fin (t' + 2), (if i = c then (1 : ZMod 2) else 0) * E₁ i q) = E₁ c q := by
        rw [Finset.sum_eq_single c]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : (∑ i : Fin (t' + 2), (if i = i1 ∧ c ≠ i1 then E₁ c a + E₁ c b else 0) * E₁ i q) =
          if c ≠ i1 then (E₁ c a + E₁ c b) * E₁ i1 q else 0 := by
        rw [Finset.sum_eq_single i1]
        · by_cases hc : c ≠ i1 <;> simp [hc]
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2]; split_ifs <;> ring
    have hE₂_0 : ∀ q, E₂ 0 q = E 0 q := fun q => by
      simp [hE₂_eq, hE₁_0, char2_add_self, hE₁_eq, hσ0]
    have hE₂_1 : E₂ i1 a ≠ E₂ i1 b := by simp [hE₂_eq, hE₁_1]
    have hE₂_other : ∀ j : Fin (t' + 2), j ≠ i1 → E₂ j a = E₂ j b := fun j hj => by
      have h1xor : E₁ i1 a + E₁ i1 b = 1 := by
        have hz : ∀ x y : ZMod 2, x ≠ y → x + y = 1 := by decide
        exact hz _ _ hE₁_1
      have hsum0 : E₂ j a + E₂ j b = 0 := by
        simp only [hE₂_eq, hj, ne_eq, not_false_eq_true, ↓reduceIte]
        calc
          E₁ j a + (E₁ j a + E₁ j b) * E₁ i1 a + (E₁ j b + (E₁ j a + E₁ j b) * E₁ i1 b)
            = (E₁ j a + E₁ j b) + (E₁ j a + E₁ j b) * (E₁ i1 a + E₁ i1 b) := by ring
          _ = (E₁ j a + E₁ j b) + (E₁ j a + E₁ j b) * 1 := by rw [h1xor]
          _ = (E₁ j a + E₁ j b) + (E₁ j a + E₁ j b) := by rw [mul_one]
          _ = 0 := char2_add_self _
      have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      exact hz _ _ hsum0
    -- Verify `colSpan E₂ ⊆ colSpan E` and `AffColIndep E₂`:
    have hspan_sub : ∀ v, v ∈ colSpan E₂ → v ∈ colSpan E := fun v ⟨c, α, hv⟩ => by
      have hE₁_span : ∀ i, E₁ i ∈ colSpan E := fun i => by
        have : E₁ i = E (σ i) := funext (hE₁_eq i)
        rw [this]; exact colSpan_col E (σ i)
      have hE₂_span : ∀ i, E₂ i ∈ colSpan E := fun i => by
        have hEq : E₂ i = ∑ k : Fin (t' + 2), fun q => M₂ k i * E₁ k q := by funext q; simp [E₂]
        rw [hEq]
        exact colSpan_finset_sum E Finset.univ (fun k => fun q => M₂ k i * E₁ k q) fun k _ =>
          colSpan_smul E (M₂ k i) (hE₁_span k)
      have hv_eq : v = (∑ j : Fin (t' + 2), fun q => c j * E₂ j q) + fun _ => α := by
        funext q; simp [hv q]
      rw [hv_eq]
      exact colSpan_add E (colSpan_finset_sum E Finset.univ _ fun j _ =>
        colSpan_smul E (c j) (hE₂_span j)) (colSpan_const E α)
    have hIndep₂ : AffColIndep E₂ := by
      intro c α hrel
      -- Rewrite `∑ j, c j * E₂ j q = ∑ i, ((M₁ * M₂) *ᵥ c) i * E i q`!
      let c1 : Fin (t' + 2) → ZMod 2 := M₂.mulVec c
      let c0 : Fin (t' + 2) → ZMod 2 := M₁.mulVec c1
      have hrel0 : ∀ q : R, (∑ i : Fin (t' + 2), c0 i * E i q) + α = 0 := fun q => by
        have hstep1 : (∑ i : Fin (t' + 2), c0 i * E i q) = ∑ k : Fin (t' + 2), c1 k * E₁ k q := by
          calc
            (∑ i : Fin (t' + 2), (∑ k : Fin (t' + 2), M₁ i k * c1 k) * E i q)
              = ∑ i : Fin (t' + 2), ∑ k : Fin (t' + 2), M₁ i k * c1 k * E i q :=
                Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
            _ = ∑ k : Fin (t' + 2), ∑ i : Fin (t' + 2), M₁ i k * c1 k * E i q := Finset.sum_comm
            _ = ∑ k : Fin (t' + 2), c1 k * (∑ i : Fin (t' + 2), M₁ i k * E i q) :=
                Finset.sum_congr rfl fun k _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have hstep2 : (∑ k : Fin (t' + 2), c1 k * E₁ k q) = ∑ j : Fin (t' + 2), c j * E₂ j q := by
          calc
            (∑ k : Fin (t' + 2), (∑ j : Fin (t' + 2), M₂ k j * c j) * E₁ k q)
              = ∑ k : Fin (t' + 2), ∑ j : Fin (t' + 2), M₂ k j * c j * E₁ k q :=
                Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
            _ = ∑ j : Fin (t' + 2), ∑ k : Fin (t' + 2), M₂ k j * c j * E₁ k q := Finset.sum_comm
            _ = ∑ j : Fin (t' + 2), c j * (∑ k : Fin (t' + 2), M₂ k j * E₁ k q) :=
                Finset.sum_congr rfl fun j _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hstep1, hstep2]; exact hrel q
      rcases hIndep c0 α hrel0 with ⟨hc0, hα⟩
      refine ⟨fun j => ?_, hα⟩
      have hc0_vec : c0 = 0 := funext hc0
      have hc1_vec : c1 = 0 := by
        have h1 := congrArg M₁.mulVec hc0_vec
        change M₁.mulVec (M₁.mulVec c1) = M₁.mulVec 0 at h1
        rw [Matrix.mulVec_mulVec, hM₁_sq, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      have hc_vec : c = 0 := by
        have h2 := congrArg M₂.mulVec hc1_vec
        change M₂.mulVec (M₂.mulVec c) = M₂.mulVec 0 at h2
        rw [Matrix.mulVec_mulVec, hM₂_sq, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
        exact h2
      exact congrFun hc_vec j
    -- Step 3: Restrict to `R' = {v : R // v ≠ a}` and `E' : Fin (t' + 1) → R' → ZMod 2` (dropping col 1)!
    let R' := {v : R // v ≠ a}
    let skip1 : Fin (t' + 1) → Fin (t' + 2) := Fin.cases 0 (fun c' => c'.succ.succ)
    have hskip1_ne1 : ∀ c : Fin (t' + 1), skip1 c ≠ i1 := fun c => by
      refine Fin.cases ?_ (fun c' => ?_) c
      · exact hi1_ne0.symm
      · intro h; have := congrArg Fin.val h; simp [skip1, i1] at this
    have hskip1_inj : Function.Injective skip1 := fun x y h => by
      refine Fin.cases (fun h => ?_) (fun x' h => ?_) x h
      · refine Fin.cases (fun _ => rfl) (fun y' h => ?_) y h
        have := congrArg Fin.val h; simp [skip1] at this
      · refine Fin.cases (fun h => ?_) (fun y' h => ?_) y h
        · have := congrArg Fin.val h; simp [skip1] at this
        · simp only [skip1, Fin.cases_succ] at h
          exact congrArg Fin.succ (Fin.succ_injective _ (Fin.succ_injective _ h))
    let E' : Fin (t' + 1) → R' → ZMod 2 := fun c q => E₂ (skip1 c) q.1
    have hcardR' : (t' + 1) + 3 ≤ Fintype.card R' := by
      have h1 : Fintype.card R' = Fintype.card R - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    have hIndep' : AffColIndep E' := by
      intro c' α hrel'
      let c_full : Fin (t' + 2) → ZMod 2 :=
        Fin.cases (c' 0) (Fin.cases 0 (fun j => c' j.succ))
      have hsum_eq : ∀ q : R, (∑ j : Fin (t' + 2), c_full j * E₂ j q) =
          ∑ k : Fin (t' + 1), c' k * E₂ (skip1 k) q := fun q => by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [c_full, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        rw [Fin.sum_univ_succ]
        simp [skip1]
      have hrel_full : ∀ q : R, (∑ j : Fin (t' + 2), c_full j * E₂ j q) + α = 0 := fun q => by
        rw [hsum_eq q]
        by_cases hqa : q = a
        · rw [hqa]
          have hEq : (∑ k : Fin (t' + 1), c' k * E₂ (skip1 k) a) =
              ∑ k : Fin (t' + 1), c' k * E₂ (skip1 k) b :=
            Finset.sum_congr rfl fun k _ => by rw [hE₂_other (skip1 k) (hskip1_ne1 k)]
          rw [hEq]; exact hrel' ⟨b, hab.symm⟩
        · exact hrel' ⟨q, hqa⟩
      rcases hIndep₂ c_full α hrel_full with ⟨hc_full, hα⟩
      refine ⟨fun k => ?_, hα⟩
      refine Fin.cases ?_ (fun k' => ?_) k
      · simpa [c_full] using hc_full 0
      · simpa [c_full] using hc_full k'.succ.succ
    -- Every `p ∈ B_set E` with `p ≠ a` and `p ≠ b` stays in `B_set E'`!
    have hmem_B' : ∀ p : R, p ∈ B_set E → ∀ (hpa : p ≠ a), p ≠ b → (⟨p, hpa⟩ : R') ∈ B_set E' := by
      intro p hpB hpa hpb
      rw [mem_B_set_iff]
      rintro ⟨c', α, hsing'⟩
      let c_full : Fin (t' + 2) → ZMod 2 :=
        Fin.cases (c' 0) (Fin.cases 0 (fun j => c' j.succ))
      have hsum_eq : ∀ q : R, (∑ j : Fin (t' + 2), c_full j * E₂ j q) =
          ∑ k : Fin (t' + 1), c' k * E₂ (skip1 k) q := fun q => by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [c_full, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        rw [Fin.sum_univ_succ]
        simp [skip1]
      have hsing₂ : Pi.single p (1 : ZMod 2) ∈ colSpan E₂ := by
        refine ⟨c_full, α, fun q => ?_⟩
        rw [hsum_eq q]
        by_cases hqa : q = a
        · rw [hqa, Pi.single_eq_of_ne hpa.symm]
          have hEq : (∑ k : Fin (t' + 1), c' k * E₂ (skip1 k) a) =
              ∑ k : Fin (t' + 1), c' k * E₂ (skip1 k) b :=
            Finset.sum_congr rfl fun k _ => by rw [hE₂_other (skip1 k) (hskip1_ne1 k)]
          rw [hEq]
          have hb0 := hsing' ⟨b, hab.symm⟩
          have hbp' : (⟨b, hab.symm⟩ : R') ≠ ⟨p, hpa⟩ := fun h => hpb (congrArg Subtype.val h).symm
          simpa [E', Pi.single_eq_of_ne hbp'] using hb0
        · have hq := hsing' ⟨q, hqa⟩
          by_cases hqp : q = p
          · subst hqp; simpa [E'] using hq
          · have hne' : (⟨q, hqa⟩ : R') ≠ ⟨p, hpa⟩ := fun h => hqp (congrArg Subtype.val h)
            simpa [E', Pi.single_eq_of_ne hqp, Pi.single_eq_of_ne hne'] using hq
      exact (mem_B_set_iff E p).mp hpB (hspan_sub _ hsing₂)
    have hsp' : SplitsB E' (E' 0) :=
      ⟨⟨⟨p1, hp1a⟩, hmem_B' p1 hp1B hp1a hp1b, by simpa [E', skip1, hE₂_0] using hp1_1⟩,
       ⟨⟨q0, hq0a⟩, hmem_B' q0 hq0B hq0a hq0b, by simpa [E', skip1, hE₂_0] using hq0_0⟩⟩
    -- Step 4: Apply IH to `(R', E')`, lift via `det_Kmat_coalesce_step` to `E₂`, then undo `M₂` and `M₁`!
    rcases det_Kmat_ne_zero (t' + 1) (by omega) hcardR' E' hIndep' hsp' with
      ⟨K0, _, _, w0, hw0, hdet0⟩
    rcases det_Kmat_coalesce_step E₂ a b hab hE₂_1 hE₂_other w0 hw0 hdet0 with
      ⟨w, hw, hdet2⟩
    refine ⟨RatFunc K0, inferInstance, inferInstance, w, hw, ?_⟩
    have hdet1 : (KmatSq w E₁ ⟨0, by omega⟩).det ≠ 0 := by
      change (KmatSq w (fun c q => ∑ j : Fin (t' + 2), M₂ j c * E₁ j q) ⟨0, by omega⟩).det ≠ 0 at hdet2
      rwa [KmatSq_col_mul_det w (by omega) E₁ M₂ hM₂_det hM₂_0] at hdet2
    change (KmatSq w (fun c q => ∑ j : Fin (t' + 2), M₁ j c * E j q) ⟨0, by omega⟩).det ≠ 0 at hdet1
    rwa [KmatSq_col_mul_det w (by omega) E M₁ hM₁_det hM₁_0] at hdet1

end Lemma5

/-! ## Section 4: Lemma 2b — Odd Partition Extraction (`extract_odd_partition`) -/

section Lemma2b

/-- Helper: swapping column `0` with column `k` in `a : Fin t → V` preserves `AffColIndep`
and transports `SplitsB E (E k)` to `SplitsB E' (E' 0)`. -/
lemma swap_col_zero {V : Type} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht : 0 < t) (L : Tournament V) (r : V)
    (a : Fin t → V) (ha_inj : Function.Injective a) (har : ∀ i : Fin t, a i ≠ r)
    (hIndep : AffColIndep (fun (i : Fin t) (q : {v : V // v ≠ r ∧ ∀ j : Fin t, v ≠ a j}) =>
      L.adj q.1 (a i) + L.adj q.1 r))
    (k : Fin t)
    (hsp : SplitsB (fun (i : Fin t) (q : {v : V // v ≠ r ∧ ∀ j : Fin t, v ≠ a j}) =>
      L.adj q.1 (a i) + L.adj q.1 r)
      (fun q => L.adj q.1 (a k) + L.adj q.1 r)) :
    ∃ a' : Fin t → V, Function.Injective a' ∧ (∀ i : Fin t, a' i ≠ r) ∧
      AffColIndep (fun (i : Fin t) (q : {v : V // v ≠ r ∧ ∀ j : Fin t, v ≠ a' j}) =>
        L.adj q.1 (a' i) + L.adj q.1 r) ∧
      SplitsB (fun (i : Fin t) (q : {v : V // v ≠ r ∧ ∀ j : Fin t, v ≠ a' j}) =>
        L.adj q.1 (a' i) + L.adj q.1 r)
        (fun q => L.adj q.1 (a' ⟨0, ht⟩) + L.adj q.1 r) := by
  let σ : Equiv.Perm (Fin t) := Equiv.swap ⟨0, ht⟩ k
  let a' : Fin t → V := a ∘ σ
  let R := {v : V // v ≠ r ∧ ∀ j : Fin t, v ≠ a j}
  let R' := {v : V // v ≠ r ∧ ∀ j : Fin t, v ≠ a' j}
  let eR : R' ≃ R :=
    { toFun := fun q => ⟨q.1, q.2.1, fun j => by
        have := q.2.2 (σ.symm j)
        simpa [a'] using this⟩
      invFun := fun q => ⟨q.1, q.2.1, fun j => q.2.2 (σ j)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E : Fin t → R → ZMod 2 := fun i q => L.adj q.1 (a i) + L.adj q.1 r
  let E' : Fin t → R' → ZMod 2 := fun i q => L.adj q.1 (a' i) + L.adj q.1 r
  have hE'_eq : ∀ i q, E' i q = E (σ i) (eR q) := fun _ _ => rfl
  refine ⟨a', ha_inj.comp σ.injective, fun i => har (σ i), ?_, ?_⟩
  · intro c α hrel
    have hrel0 : ∀ q : R, (∑ j : Fin t, c (σ.symm j) * E j q) + α = 0 := fun q => by
      have h1 := hrel (eR.symm q)
      rw [← Equiv.sum_comp σ.symm] at h1
      simpa [E', E, eR, a'] using h1
    rcases hIndep (c ∘ σ.symm) α hrel0 with ⟨hc, hα⟩
    exact ⟨fun j => by simpa using hc (σ j), hα⟩
  · have hmem_B' : ∀ q : R, q ∈ B_set E → eR.symm q ∈ B_set E' := fun q hqB => by
      rw [mem_B_set_iff] at hqB ⊢
      rintro ⟨c', α, hsing'⟩
      apply hqB
      refine ⟨c' ∘ σ.symm, α, fun x => ?_⟩
      have hx := hsing' (eR.symm x)
      have hsum : (∑ j : Fin t, c' (σ.symm j) * E j x) = ∑ j : Fin t, c' j * E' j (eR.symm x) := by
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun j _ => by simp [E', E, eR, a']
      dsimp only [Function.comp_apply]
      rw [hsum]
      by_cases hxq : x = q
      · subst hxq; simpa using hx
      · have hne : eR.symm x ≠ eR.symm q := fun h => hxq (eR.symm.injective h)
        simpa [Pi.single_eq_of_ne hxq, Pi.single_eq_of_ne hne] using hx
    rcases hsp with ⟨⟨p, hpB, hp1⟩, ⟨q, hqB, hq0⟩⟩
    exact ⟨⟨eR.symm p, hmem_B' p hpB, by simpa [a', σ, eR] using hp1⟩,
           ⟨eR.symm q, hmem_B' q hqB, by simpa [a', σ, eR] using hq0⟩⟩

/-- **Lemma 2b (`extract_odd_partition`):** For every `t ≥ 2`, every vertex set `V` of size
`2t + 5`, and every tournament `L` on `V`, there exist a target `r ∈ V` and `t` distinct
vertices `a : Fin t → V` (disjoint from `r`) such that on `R = V \ ({r} ∪ range a)` (`|R| = t + 4`),
the `t` columns `E_i(q) = L_{q, a_i} + L_{q, r}` satisfy BOTH `AffColIndep E` AND `SplitsB E (E 0)`. -/
theorem extract_odd_partition {V : Type} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht : 2 ≤ t) (hN : Fintype.card V = 2 * t + 5) (L : Tournament V) :
    ∃ (r : V) (a : Fin t → V),
      Function.Injective a ∧ (∀ i : Fin t, a i ≠ r) ∧
      AffColIndep (fun (i : Fin t) (q : {v : V // v ≠ r ∧ ∀ j : Fin t, v ≠ a j}) =>
        L.adj q.1 (a i) + L.adj q.1 r) ∧
      SplitsB (fun (i : Fin t) (q : {v : V // v ≠ r ∧ ∀ j : Fin t, v ≠ a j}) =>
        L.adj q.1 (a i) + L.adj q.1 r)
        (fun q => L.adj q.1 (a ⟨0, by omega⟩) + L.adj q.1 r) := by
  classical
  -- Step 1: Delete an arbitrary vertex `v₀` and apply `extract_even_partition` on `V₀ = V \ {v₀}`!
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  let V₀ := {v : V // v ≠ v₀}
  have hcardV₀ : Fintype.card V₀ = 2 * t + 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hN]; omega
  rcases extract_even_partition (by omega : 1 ≤ t) hcardV₀ (inducedTournament L (fun v => v ≠ v₀)) with
    ⟨r₀, a₀, ha₀_inj, ha₀r, hIndep₀⟩
  let r : V := r₀.1
  let a : Fin t → V := fun i => (a₀ i).1
  have ha_inj : Function.Injective a := fun i j h => ha₀_inj (Subtype.ext h)
  have har : ∀ i : Fin t, a i ≠ r := fun i h => ha₀r i (Subtype.ext h)
  let R := {v : V // v ≠ r ∧ ∀ j : Fin t, v ≠ a j}
  let E : Fin t → R → ZMod 2 := fun i q => L.adj q.1 (a i) + L.adj q.1 r
  -- Lift `AffColIndep` from `R₀ ⊂ R` to `R`:
  have hIndep : AffColIndep E := by
    intro c α hrel
    refine hIndep₀ c α fun q₀ => ?_
    exact hrel ⟨q₀.1.1, fun h => q₀.2.1 (Subtype.ext h), fun j h => q₀.2.2 j (Subtype.ext h)⟩
  -- Step 2: If ANY column `E k` splits `B(E)`, swap `0 ↔ k` and we are done!
  by_cases hex_sp : ∃ k : Fin t, SplitsB E (E k)
  · rcases hex_sp with ⟨k, hk⟩
    rcases swap_col_zero (by omega : 0 < t) L r a ha_inj har hIndep k hk with
      ⟨a', ha'_inj, ha'r, hIndep', hsp'⟩
    exact ⟨r, a', ha'_inj, ha'r, hIndep', hsp'⟩
  -- Step 3: Otherwise, EVERY `E j` is constant on `B(E)` ⇒ `|S(E)| = t`, `|B(E)| = 4`,
  -- and `{A_j = E_j + d_j}` is a basis of `S(E) → ZMod 2`!
  have hR_card : Fintype.card R = t + 4 := by
    let S_del : Finset V := insert r (Finset.univ.image a)
    have hS_del : S_del.card = t + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [har]),
        Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
    have hR_eq : Fintype.card R = (Finset.univ \ S_del).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp [S_del, eq_comm]
    rw [hR_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, hN, hS_del]
    omega
  -- Cardinality of `colSpan E` equals `2 ^ (t + 1)` by `AffColIndep E`:
  let φ_span : (Fin t → ZMod 2) × ZMod 2 → (R → ZMod 2) :=
    fun p q => (∑ j : Fin t, p.1 j * E j q) + p.2
  have hφ_inj : Function.Injective φ_span := by
    intro ⟨c₁, α₁⟩ ⟨c₂, α₂⟩ h
    have hrel : ∀ q : R, (∑ j : Fin t, (c₁ j + c₂ j) * E j q) + (α₁ + α₂) = 0 := fun q => by
      have hq := congrFun h q
      simp only [φ_span] at hq
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hsum : (∑ j : Fin t, c₁ j * E j q) + (∑ j : Fin t, c₂ j * E j q) + (α₁ + α₂) =
          ((∑ j : Fin t, c₁ j * E j q) + α₁) + ((∑ j : Fin t, c₂ j * E j q) + α₂) := by ring
      rw [hsum, hq, char2_add_self]
    rcases hIndep (fun j => c₁ j + c₂ j) (α₁ + α₂) hrel with ⟨hc, hα⟩
    have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact Prod.ext (funext fun j => hz _ _ (hc j)) (hz _ _ hα)
  have hφ_mem : ∀ v, v ∈ colSpan E ↔ v ∈ Finset.univ.image φ_span := fun v => by
    simp only [colSpan, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, φ_span]
    constructor
    · rintro ⟨c, α, hv⟩; exact ⟨c, α, funext fun q => (hv q).symm⟩
    · rintro ⟨c, α, hv⟩; exact ⟨c, α, fun q => (congrFun hv q).symm⟩
  have hspan_card : (Finset.univ.image φ_span).card = 2 ^ (t + 1) := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ]
  -- `B_set E` MUST be nonempty (else `2 ^ (t + 4) ≤ 2 ^ (t + 1)`):
  have hB_nonempty : (B_set E).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hSuniv : S_set E = Finset.univ := by
      ext p; simp only [Finset.mem_univ, iff_true]
      by_contra hnotS
      have hpB : p ∈ B_set E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hnotS⟩
      rw [hempty] at hpB; exact absurd hpB (Finset.notMem_empty p)
    have hall : ∀ v : R → ZMod 2, v ∈ Finset.univ.image φ_span := fun v => by
      rw [← hφ_mem]
      have hv : v = ∑ p ∈ S_set E, fun q => v p * Pi.single (M := fun _ => ZMod 2) p (1 : ZMod 2) q := by
        funext q; rw [hSuniv, Finset.sum_apply, Finset.sum_eq_single q]
        · simp
        · intro p _ hpq; simp [Pi.single_eq_of_ne (Ne.symm hpq)]
        · intro h; exact absurd (Finset.mem_univ q) h
      rw [hv]
      exact colSpan_finset_sum E (S_set E) _ fun p hp =>
        colSpan_smul E (v p) ((mem_S_set_iff E p).mp hp)
    have hle : Fintype.card (R → ZMod 2) ≤ (Finset.univ.image φ_span).card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card fun v _ => hall v
    rw [Fintype.card_fun, ZMod.card, hR_card, hspan_card] at hle
    have hlt : 2 ^ (t + 1) < 2 ^ (t + 4) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  -- Upper bound `|S_set E| ≤ t`:
  have hS_le : (S_set E).card ≤ t := by
    rcases hB_nonempty with ⟨q₀, hq₀B⟩
    have h1B : (fun q : R => if q ∈ B_set E then (1 : ZMod 2) else 0) ∈ colSpan E := by
      have h1S : (∑ x ∈ S_set E, Pi.single (M := fun _ => ZMod 2) x (1 : ZMod 2)) ∈ colSpan E :=
        colSpan_finset_sum E (S_set E) _ fun x hx => (mem_S_set_iff E x).mp hx
      have heq : (fun q : R => if q ∈ B_set E then (1 : ZMod 2) else 0) =
          (fun _ : R => (1 : ZMod 2)) + ∑ x ∈ S_set E, Pi.single (M := fun _ => ZMod 2) x (1 : ZMod 2) := by
        funext q
        simp only [Pi.add_apply, Finset.sum_apply]
        by_cases hqS : q ∈ S_set E
        · have hqB : q ∉ B_set E := fun h => (Finset.mem_sdiff.mp h).2 hqS
          rw [if_neg hqB, Finset.sum_eq_single q]
          · simp [char2_add_self]
          · intro x _ hxq; simp [Pi.single_eq_of_ne (Ne.symm hxq)]
          · intro h; exact absurd hqS h
        · have hqB : q ∈ B_set E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqS⟩
          rw [if_pos hqB, Finset.sum_eq_zero]
          · simp
          · intro x hx; have hne : q ≠ x := fun h => hqS (h ▸ hx); simp [Pi.single_eq_of_ne hne]
      rw [heq]
      exact colSpan_add E (colSpan_const E 1) h1S
    let ψ : (S_set E → ZMod 2) × ZMod 2 → (R → ZMod 2) := fun p q =>
      if hqS : q ∈ S_set E then p.1 ⟨q, hqS⟩ else p.2
    have hψ_inj : Function.Injective ψ := by
      intro ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ h
      have hb : b₁ = b₂ := by
        have hq := congrFun h q₀
        have hq₀S : q₀ ∉ S_set E := (Finset.mem_sdiff.mp hq₀B).2
        simpa [ψ, hq₀S] using hq
      have hf : f₁ = f₂ := funext fun ⟨x, hx⟩ => by
        have hq := congrFun h x
        simpa [ψ, hx] using hq
      exact Prod.ext hf hb
    have hψ_mem : ∀ p, ψ p ∈ Finset.univ.image φ_span := fun ⟨f, b⟩ => by
      rw [← hφ_mem]
      have heq : ψ (f, b) = (∑ x ∈ S_set E, fun q => (if hx : x ∈ S_set E then f ⟨x, hx⟩ else 0) *
            Pi.single (M := fun _ => ZMod 2) x (1 : ZMod 2) q) +
          (fun q => b * (if q ∈ B_set E then (1 : ZMod 2) else 0)) := by
        funext q
        simp only [ψ, Pi.add_apply, Finset.sum_apply]
        by_cases hqS : q ∈ S_set E
        · have hqB : q ∉ B_set E := fun h => (Finset.mem_sdiff.mp h).2 hqS
          rw [dif_pos hqS, if_neg hqB, mul_zero, add_zero, Finset.sum_eq_single q]
          · simp [hqS]
          · intro x _ hxq; simp [Pi.single_eq_of_ne (Ne.symm hxq)]
          · intro h; exact absurd hqS h
        · have hqB : q ∈ B_set E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqS⟩
          rw [dif_neg hqS, if_pos hqB, mul_one, Finset.sum_eq_zero, zero_add]
          intro x hx; have hne : q ≠ x := fun h => hqS (h ▸ hx); simp [Pi.single_eq_of_ne hne]
      rw [heq]
      exact colSpan_add E
        (colSpan_finset_sum E (S_set E) _ fun x hx => colSpan_smul E _ ((mem_S_set_iff E x).mp hx))
        (colSpan_smul E b h1B)
    have hcard_le : Fintype.card ((S_set E → ZMod 2) × ZMod 2) ≤ (Finset.univ.image φ_span).card := by
      have h1 : (Finset.univ.image ψ).card ≤ (Finset.univ.image φ_span).card :=
        Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩; exact hψ_mem p
      rwa [Finset.card_image_of_injective _ hψ_inj, Finset.card_univ] at h1
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card, hspan_card, ← pow_succ] at hcard_le
    have hle := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard_le
    omega
  -- Every `E j` is constant `d j` on `B_set E`!
  rcases hB_nonempty with ⟨q_ref, hq_ref⟩
  let d : Fin t → ZMod 2 := fun j => E j q_ref
  have hE_const_B : ∀ (j : Fin t) (q : R), q ∈ B_set E → E j q = d j := fun j q hqB => by
    by_contra hne
    apply hex_sp
    refine ⟨j, ?_⟩
    have h01 : E j q = 0 ∨ E j q = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (E j q)
    rcases h01 with hq0 | hq1
    · have href1 : E j q_ref = 1 := by
        have hz : ∀ x y : ZMod 2, x ≠ y → x = 0 → y = 1 := by decide
        exact hz _ _ hne hq0
      exact ⟨⟨q_ref, hq_ref, href1⟩, ⟨q, hqB, hq0⟩⟩
    · have href0 : E j q_ref = 0 := by
        have hz : ∀ x y : ZMod 2, x ≠ y → x = 1 → y = 0 := by decide
        exact hz _ _ hne hq1
      exact ⟨⟨q, hqB, hq1⟩, ⟨q_ref, hq_ref, href0⟩⟩
  -- Define `A j s = E j s + d j` on `S_set E`; they are linearly independent ⇒ `|S_set E| = t` and form a basis!
  let A_S : Fin t → S_set E → ZMod 2 := fun j s => E j s.1 + d j
  let linA : (Fin t → ZMod 2) → (S_set E → ZMod 2) := fun c s => ∑ j : Fin t, c j * A_S j s
  have hlinA_inj : Function.Injective linA := by
    intro c₁ c₂ h
    have hrel : ∀ q : R, (∑ j : Fin t, (c₁ j + c₂ j) * E j q) + (∑ j : Fin t, (c₁ j + c₂ j) * d j) = 0 := fun q => by
      have hrewrite : (∑ j : Fin t, (c₁ j + c₂ j) * E j q) + (∑ j : Fin t, (c₁ j + c₂ j) * d j) =
          ∑ j : Fin t, (c₁ j + c₂ j) * (E j q + d j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hrewrite]
      by_cases hqS : q ∈ S_set E
      · have hs := congrFun h ⟨q, hqS⟩
        simp only [linA, A_S] at hs
        have hsum : (∑ j : Fin t, (c₁ j + c₂ j) * (E j q + d j)) =
            (∑ j : Fin t, c₁ j * (E j q + d j)) + ∑ j : Fin t, c₂ j * (E j q + d j) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsum, hs, char2_add_self]
      · have hqB : q ∈ B_set E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqS⟩
        refine Finset.sum_eq_zero fun j _ => by rw [hE_const_B j q hqB, char2_add_self, mul_zero]
    have hc := (hIndep (fun j => c₁ j + c₂ j) _ hrel).1
    have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact funext fun j => hz _ _ (hc j)
  have hS_ge : t ≤ (S_set E).card := by
    have hcard := Fintype.card_le_of_injective linA hlinA_inj
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card] at hcard
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard
  have hS_card : (S_set E).card = t := le_antisymm hS_le hS_ge
  have hB_card : (B_set E).card = 4 := by
    rw [B_set, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, hR_card, hS_card]
    omega
  have hlinA_bij : Function.Bijective linA := by
    refine ⟨hlinA_inj, (Fintype.bijective_iff_injective_and_card linA).mpr ⟨hlinA_inj, ?_⟩ |>.2⟩
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hS_card]
  -- Step 4: Switched 4-tournament `H` on `B_set E`: find `x ∈ B_set E` with `indeg_H(x) ∈ {1, 2}`!
  let H_adj : R → R → ZMod 2 := fun p q => L.adj p.1 q.1 + L.adj p.1 r + L.adj q.1 r
  have hH_diag : ∀ p : R, H_adj p p = 0 := fun p => by
    simp only [H_adj, L.irrefl, zero_add, char2_add_self]
  have hH_comp : ∀ p q : R, p ≠ q → H_adj p q + H_adj q p = 1 := fun p q hpq => by
    have hc := L.complete p.1 q.1 (fun h => hpq (Subtype.ext h))
    simp only [H_adj]
    calc
      L.adj p.1 q.1 + L.adj p.1 r + L.adj q.1 r + (L.adj q.1 p.1 + L.adj q.1 r + L.adj p.1 r)
        = (L.adj p.1 q.1 + L.adj q.1 p.1) + (L.adj p.1 r + L.adj p.1 r) + (L.adj q.1 r + L.adj q.1 r) := by ring
      _ = 1 + 0 + 0 := by rw [hc, char2_add_self, char2_add_self]
      _ = 1 := by ring
  let indeg : R → ℕ := fun x => ((B_set E).filter fun q => H_adj q x = 1).card
  have hex_x : ∃ x ∈ B_set E, indeg x = 1 ∨ indeg x = 2 := by
    have h0_le : ((B_set E).filter fun x => indeg x = 0).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra huv
      have huB : u ∈ B_set E := (Finset.mem_filter.mp hu).1
      have hvB : v ∈ B_set E := (Finset.mem_filter.mp hv).1
      have hu0 : indeg u = 0 := (Finset.mem_filter.mp hu).2
      have hv0 : indeg v = 0 := (Finset.mem_filter.mp hv).2
      have hcomp := hH_comp u v huv
      have h01 : H_adj u v = 0 ∨ H_adj u v = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (H_adj u v)
      rcases h01 with huv0 | huv1
      · have hvu1 : H_adj v u = 1 := by simpa [huv0] using hcomp
        have hpos : 0 < indeg u := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvB, hvu1⟩⟩
        omega
      · have hpos : 0 < indeg v := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, huv1⟩⟩
        omega
    have h3_le : ((B_set E).filter fun x => indeg x = 3).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra huv
      have huB : u ∈ B_set E := (Finset.mem_filter.mp hu).1
      have hvB : v ∈ B_set E := (Finset.mem_filter.mp hv).1
      have hu3 : indeg u = 3 := (Finset.mem_filter.mp hu).2
      have hv3 : indeg v = 3 := (Finset.mem_filter.mp hv).2
      -- Every `q ∈ B_set E \ {u}` must have `H_adj q u = 1`:
      have hsub_u : ((B_set E).filter fun q => H_adj q u = 1) ⊆ (B_set E).erase u := fun q hq => by
        refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hq).1⟩
        intro hqu; subst hqu
        have := (Finset.mem_filter.mp hq).2; rw [hH_diag] at this; exact absurd this (by decide)
      have heq_u : ((B_set E).filter fun q => H_adj q u = 1) = (B_set E).erase u := by
        change ((B_set E).filter fun q => H_adj q u = 1).card = 3 at hu3
        exact Finset.eq_of_subset_of_card_le hsub_u (by rw [Finset.card_erase_of_mem huB, hB_card]; omega)
      have hv_mem : v ∈ (B_set E).filter fun q => H_adj q u = 1 :=
        heq_u ▸ Finset.mem_erase.mpr ⟨Ne.symm huv, hvB⟩
      have hvu1 : H_adj v u = 1 := (Finset.mem_filter.mp hv_mem).2
      have huv0 : H_adj u v = 0 := by
        have hcomp := hH_comp u v huv
        have hz : ∀ x y : ZMod 2, x + y = 1 → y = 1 → x = 0 := by decide
        exact hz _ _ hcomp hvu1
      have hsub_v : ((B_set E).filter fun q => H_adj q v = 1) ⊆ ((B_set E).erase v).erase u := fun q hq => by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hq).1⟩⟩
        · intro hqu; subst hqu; rw [(Finset.mem_filter.mp hq).2] at huv0; exact absurd huv0 (by decide)
        · intro hqv; subst hqv; have := (Finset.mem_filter.mp hq).2; rw [hH_diag] at this; exact absurd this (by decide)
      have hle2 : indeg v ≤ 2 := by
        have h1 := Finset.card_le_card hsub_v
        have hu_er : u ∈ (B_set E).erase v := Finset.mem_erase.mpr ⟨huv, huB⟩
        rw [Finset.card_erase_of_mem hu_er, Finset.card_erase_of_mem hvB, hB_card] at h1
        exact h1
      omega
    have hrem_pos : 0 < (B_set E \ (((B_set E).filter fun x => indeg x = 0) ∪
        ((B_set E).filter fun x => indeg x = 3))).card := by
      have hu_le : (((B_set E).filter fun x => indeg x = 0) ∪
          ((B_set E).filter fun x => indeg x = 3)).card ≤ 2 :=
        (Finset.card_union_le _ _).trans (by omega)
      have := Finset.le_card_sdiff (((B_set E).filter fun x => indeg x = 0) ∪
          ((B_set E).filter fun x => indeg x = 3)) (B_set E)
      omega
    rcases Finset.card_pos.mp hrem_pos with ⟨x, hx⟩
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hx
    have hxB : x ∈ B_set E := hx.1
    have hne0 : indeg x ≠ 0 := fun h => hx.2 (Or.inl ⟨hxB, h⟩)
    have hne3 : indeg x ≠ 3 := fun h => hx.2 (Or.inr ⟨hxB, h⟩)
    have hle3 : indeg x ≤ 3 := by
      have hsub : ((B_set E).filter fun q => H_adj q x = 1) ⊆ (B_set E).erase x := fun q hq => by
        refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hq).1⟩
        intro hqx; subst hqx; have := (Finset.mem_filter.mp hq).2; rw [hH_diag] at this; exact absurd this (by decide)
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxB, hB_card] at this
      exact this
    exact ⟨x, hxB, by omega⟩
  rcases hex_x with ⟨x, hxB, hx_deg⟩
  -- Define `c₀` and `Q_x` taking `(1, 0, 0)` on `B_set E \ {x}`:
  let δ_deg : ZMod 2 := if indeg x = 1 then 0 else 1
  let c₀ : ZMod 2 := L.adj x.1 r + δ_deg
  let Q_x : V → ZMod 2 := fun v => L.adj v x.1 + L.adj v r + c₀
  have hQ_on_B : ∀ q : R, Q_x q.1 = H_adj q x + δ_deg := fun q => by
    simp only [Q_x, H_adj, c₀]; ring
  -- Pick the unique `q₀ ∈ B \ {x}` with `Q_x q₀ = 1` and the two `q₁, q₂ ∈ B \ {x}` with `Q_x = 0`!
  let B_er : Finset R := (B_set E).erase x
  have hB_er_card : B_er.card = 3 := by rw [Finset.card_erase_of_mem hxB, hB_card]
  have hQ1_card : (B_er.filter fun q => Q_x q.1 = 1).card = 1 := by
    rcases hx_deg with h1 | h2
    · have heq : (B_er.filter fun q => Q_x q.1 = 1) = ((B_set E).filter fun q => H_adj q x = 1) := by
        ext q
        simp only [B_er, Finset.mem_filter, Finset.mem_erase, hQ_on_B, δ_deg, h1, ↓reduceIte, add_zero]
        constructor
        · rintro ⟨⟨_, hqB⟩, hH⟩; exact ⟨hqB, hH⟩
        · rintro ⟨hqB, hH⟩
          refine ⟨⟨?_, hqB⟩, hH⟩
          intro hqx; subst hqx; rw [hH_diag] at hH; exact absurd hH (by decide)
      rw [heq]; exact h1
    · have hne1 : indeg x ≠ 1 := by omega
      have heq : (B_er.filter fun q => Q_x q.1 = 1) = B_er \ ((B_set E).filter fun q => H_adj q x = 1) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_sdiff, hQ_on_B, δ_deg, hne1, ↓reduceIte]
        have h01 : H_adj q x = 0 ∨ H_adj q x = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (H_adj q x)
        constructor
        · rintro ⟨hqB, hQ1⟩
          refine ⟨hqB, fun ⟨_, hH1⟩ => ?_⟩
          rw [hH1] at hQ1; exact absurd hQ1 (by decide)
        · rintro ⟨hqB, hnot⟩
          refine ⟨hqB, ?_⟩
          rcases h01 with hH0 | hH1
          · simp [hH0]
          · exact absurd ⟨(Finset.mem_erase.mp hqB).2, hH1⟩ hnot
      have hsub : ((B_set E).filter fun q => H_adj q x = 1) ⊆ B_er := fun q hq => by
        refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hq).1⟩
        intro hqx; subst hqx; have := (Finset.mem_filter.mp hq).2; rw [hH_diag] at this; exact absurd this (by decide)
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hB_er_card]
      exact Nat.sub_eq_of_eq_add (by omega : 3 = 1 + indeg x)
  have hQ0_card : (B_er.filter fun q => Q_x q.1 = 0).card = 2 := by
    have hdisj : Disjoint (B_er.filter fun q => Q_x q.1 = 0) (B_er.filter fun q => Q_x q.1 = 1) :=
      Finset.disjoint_filter.mpr fun q _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
    have hunion : (B_er.filter fun q => Q_x q.1 = 0) ∪ (B_er.filter fun q => Q_x q.1 = 1) = B_er := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter]
      have h01 : Q_x q.1 = 0 ∨ Q_x q.1 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Q_x q.1)
      tauto
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hB_er_card, hQ1_card] at hsum
    omega
  rcases Finset.card_eq_one.mp hQ1_card with ⟨q₀, hq₀_set⟩
  rcases Finset.card_eq_two.mp hQ0_card with ⟨q₁, q₂, hq₁₂, hq₁₂_set⟩
  have hq₀_mem : q₀ ∈ B_er.filter fun q => Q_x q.1 = 1 := hq₀_set ▸ Finset.mem_singleton_self q₀
  have hq₁_mem : q₁ ∈ B_er.filter fun q => Q_x q.1 = 0 := hq₁₂_set ▸ Finset.mem_insert_self q₁ {q₂}
  have hq₂_mem : q₂ ∈ B_er.filter fun q => Q_x q.1 = 0 :=
    hq₁₂_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
  have hq₀_B : q₀ ∈ B_set E := (Finset.mem_erase.mp (Finset.mem_filter.mp hq₀_mem).1).2
  have hq₀_nex : q₀ ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hq₀_mem).1).1
  have hq₀_Q : Q_x q₀.1 = 1 := (Finset.mem_filter.mp hq₀_mem).2
  have hq₁_B : q₁ ∈ B_set E := (Finset.mem_erase.mp (Finset.mem_filter.mp hq₁_mem).1).2
  have hq₁_nex : q₁ ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hq₁_mem).1).1
  have hq₁_Q : Q_x q₁.1 = 0 := (Finset.mem_filter.mp hq₁_mem).2
  have hq₂_B : q₂ ∈ B_set E := (Finset.mem_erase.mp (Finset.mem_filter.mp hq₂_mem).1).2
  have hq₂_nex : q₂ ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hq₂_mem).1).1
  have hq₂_Q : Q_x q₂.1 = 0 := (Finset.mem_filter.mp hq₂_mem).2
  -- Step 5: Analyze swapping `x ↔ a j` for EVERY `j : Fin t`!
  let a_sw : Fin t → Fin t → V := fun j i => if i = j then x.1 else a i
  have ha_sw_inj : ∀ j : Fin t, Function.Injective (a_sw j) := fun j i₁ i₂ h => by
    simp only [a_sw] at h
    by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
    · exact h1.trans h2.symm
    · simp only [if_pos h1, if_neg h2] at h; exact absurd h (x.2.2 i₂)
    · simp only [if_neg h1, if_pos h2] at h; exact absurd h.symm (x.2.2 i₁)
    · simp only [if_neg h1, if_neg h2] at h; exact ha_inj h
  have ha_sw_r : ∀ (j i : Fin t), a_sw j i ≠ r := fun j i => by
    simp only [a_sw]; split_ifs
    · exact x.2.1
    · exact har i
  let R_sw : Fin t → Type := fun j => {v : V // v ≠ r ∧ ∀ i : Fin t, v ≠ a_sw j i}
  let E_sw : ∀ j : Fin t, Fin t → R_sw j → ZMod 2 := fun j i q => L.adj q.1 (a_sw j i) + L.adj q.1 r
  -- Helper: embed `q ∈ R \ {x}` into `R_sw j`, and embed `a j` into `R_sw j`!
  let embR : ∀ (j : Fin t) (q : R), q ≠ x → R_sw j := fun j q hqx =>
    ⟨q.1, q.2.1, fun i => by
      simp only [a_sw]; split_ifs
      · exact fun h => hqx (Subtype.ext h)
      · exact q.2.2 i⟩
  let embAj : ∀ j : Fin t, R_sw j := fun j =>
    ⟨a j, har j, fun i => by
      simp only [a_sw]; split_ifs with hij
      · exact (x.2.2 j).symm
      · exact fun h => hij (ha_inj h).symm⟩
  -- For every `j : Fin t`, `AffColIndep (E_sw j)` holds AND `q₁ ∈ B_set (E_sw j)` AND `a j ∈ B_set (E_sw j)`!
  have hIndep_sw : ∀ j : Fin t, AffColIndep (E_sw j) := fun j c α hrel => by
    let β : ZMod 2 := α + (∑ i ∈ Finset.univ.erase j, c i * d i) + c j * c₀
    have hrew : ∀ q : R_sw j, (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r + d i)) +
        c j * Q_x q.1 + β = 0 := fun q => by
      have hq := hrel q
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hq
      have h1 : (∑ i ∈ Finset.univ.erase j, c i * E_sw j i q) =
          ∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r) :=
        Finset.sum_congr rfl fun i hi => by simp [E_sw, a_sw, Finset.ne_of_mem_erase hi]
      have h2 : E_sw j j q = L.adj q.1 x.1 + L.adj q.1 r := by simp [E_sw, a_sw]
      rw [h1, h2] at hq
      have hsum : (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r + d i)) =
          (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r)) +
          ∑ i ∈ Finset.univ.erase j, c i * d i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      calc
        (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r)) +
            (∑ i ∈ Finset.univ.erase j, c i * d i) + c j * (L.adj q.1 x.1 + L.adj q.1 r + c₀) +
            (α + (∑ i ∈ Finset.univ.erase j, c i * d i) + c j * c₀)
          = (c j * (L.adj q.1 x.1 + L.adj q.1 r) +
              (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r)) + α) +
            ((∑ i ∈ Finset.univ.erase j, c i * d i) + (∑ i ∈ Finset.univ.erase j, c i * d i)) +
            (c j * c₀ + c j * c₀) := by ring
        _ = 0 + 0 + 0 := by
            rw [hq, char2_add_self (∑ i ∈ Finset.univ.erase j, c i * d i), char2_add_self (c j * c₀)]
        _ = 0 := by ring
    -- Evaluate at `q₁`: `β = 0`!
    have hβ : β = 0 := by
      have h1 := hrew (embR j q₁ hq₁_nex)
      have hs0 : (∑ i ∈ Finset.univ.erase j, c i * (L.adj q₁.1 (a i) + L.adj q₁.1 r + d i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : L.adj q₁.1 (a i) + L.adj q₁.1 r = d i := hE_const_B i q₁ hq₁_B
          rw [this, char2_add_self, mul_zero]
      simpa [embR, hs0, hq₁_Q] using h1
    -- Evaluate at `q₀`: `c j = 0`!
    have hcj : c j = 0 := by
      have h0 := hrew (embR j q₀ hq₀_nex)
      have hs0 : (∑ i ∈ Finset.univ.erase j, c i * (L.adj q₀.1 (a i) + L.adj q₀.1 r + d i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : L.adj q₀.1 (a i) + L.adj q₀.1 r = d i := hE_const_B i q₀ hq₀_B
          rw [this, char2_add_self, mul_zero]
      simpa [embR, hs0, hq₀_Q, hβ] using h0
    -- Evaluate on `S_set E`: `linA c = 0`, so `c = 0`!
    have hlin0 : linA c = 0 := funext fun s => by
      have hs_nex : s.1 ≠ x := fun h => (Finset.mem_sdiff.mp hxB).2 (h ▸ s.2)
      have h := hrew (embR j s.1 hs_nex)
      simp only [embR, hcj, zero_mul, add_zero, hβ] at h
      simp only [linA, A_S, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hcj, zero_mul, zero_add]
      exact h
    have hc0 : c = 0 := hlinA_inj (hlin0.trans (by funext s; simp [linA]))
    refine ⟨fun i => congrFun hc0 i, ?_⟩
    have hβ' := hβ
    simp only [β, hc0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hβ'
    exact hβ'
  have hq₁_B_sw : ∀ j : Fin t, embR j q₁ hq₁_nex ∈ B_set (E_sw j) := fun j => by
    rw [mem_B_set_iff]
    rintro ⟨c, α, hsing⟩
    have h1 := hsing (embR j q₁ hq₁_nex)
    have h2 := hsing (embR j q₂ hq₂_nex)
    have hne12 : embR j q₂ hq₂_nex ≠ embR j q₁ hq₁_nex := fun h =>
      hq₁₂.symm (Subtype.ext (congrArg (Subtype.val : R_sw j → V) h))
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne12] at h1 h2
    have hEq : (∑ i : Fin t, c i * E_sw j i (embR j q₁ hq₁_nex)) + α =
        (∑ i : Fin t, c i * E_sw j i (embR j q₂ hq₂_nex)) + α := by
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; simp only [E_sw, embR, a_sw]
      split_ifs
      · have hq1 : L.adj q₁.1 x.1 + L.adj q₁.1 r = c₀ := by
          have hz : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
          exact hz _ _ hq₁_Q
        have hq2 : L.adj q₂.1 x.1 + L.adj q₂.1 r = c₀ := by
          have hz : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
          exact hz _ _ hq₂_Q
        rw [hq1, hq2]
      · exact (hE_const_B i q₁ hq₁_B).trans (hE_const_B i q₂ hq₂_B).symm
    rw [← h1, ← h2] at hEq
    exact absurd hEq (by decide)
  have haj_B_sw : ∀ j : Fin t, embAj j ∈ B_set (E_sw j) := fun j => by
    rw [mem_B_set_iff]
    rintro ⟨c, α, hsing⟩
    let β : ZMod 2 := α + (∑ i ∈ Finset.univ.erase j, c i * d i) + c j * c₀
    have hrew : ∀ q : R_sw j, Pi.single (M := fun _ => ZMod 2) (embAj j) (1 : ZMod 2) q =
        (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r + d i)) +
        c j * Q_x q.1 + β := fun q => by
      have hq := hsing q
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hq
      have h1 : (∑ i ∈ Finset.univ.erase j, c i * E_sw j i q) =
          ∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r) :=
        Finset.sum_congr rfl fun i hi => by simp [E_sw, a_sw, Finset.ne_of_mem_erase hi]
      have h2 : E_sw j j q = L.adj q.1 x.1 + L.adj q.1 r := by simp [E_sw, a_sw]
      rw [h1, h2] at hq
      have hsum : (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r + d i)) =
          (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r)) +
          ∑ i ∈ Finset.univ.erase j, c i * d i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hq]
      calc
        c j * (L.adj q.1 x.1 + L.adj q.1 r) +
            (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r)) + α
          = (c j * (L.adj q.1 x.1 + L.adj q.1 r) +
              (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r)) + α) +
            ((∑ i ∈ Finset.univ.erase j, c i * d i) + (∑ i ∈ Finset.univ.erase j, c i * d i)) +
            (c j * c₀ + c j * c₀) := by rw [char2_add_self, char2_add_self]; ring
        _ = _ := by ring
    have hne_q1 : embR j q₁ hq₁_nex ≠ embAj j := fun h => q₁.2.2 j (congrArg Subtype.val h)
    have hne_q0 : embR j q₀ hq₀_nex ≠ embAj j := fun h => q₀.2.2 j (congrArg Subtype.val h)
    have hβ : β = 0 := by
      have h1 := hrew (embR j q₁ hq₁_nex)
      have hs0 : (∑ i ∈ Finset.univ.erase j, c i * (L.adj q₁.1 (a i) + L.adj q₁.1 r + d i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : L.adj q₁.1 (a i) + L.adj q₁.1 r = d i := hE_const_B i q₁ hq₁_B
          rw [this, char2_add_self, mul_zero]
      simpa [embR, Pi.single_eq_of_ne hne_q1, hs0, hq₁_Q] using h1.symm
    have hcj : c j = 0 := by
      have h0 := hrew (embR j q₀ hq₀_nex)
      have hs0 : (∑ i ∈ Finset.univ.erase j, c i * (L.adj q₀.1 (a i) + L.adj q₀.1 r + d i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : L.adj q₀.1 (a i) + L.adj q₀.1 r = d i := hE_const_B i q₀ hq₀_B
          rw [this, char2_add_self, mul_zero]
      simpa [embR, Pi.single_eq_of_ne hne_q0, hs0, hq₀_Q, hβ] using h0.symm
    have hlin0 : linA c = 0 := funext fun s => by
      have hs_nex : s.1 ≠ x := fun h => (Finset.mem_sdiff.mp hxB).2 (h ▸ s.2)
      have hne_s : embR j s.1 hs_nex ≠ embAj j := fun h => s.1.2.2 j (congrArg Subtype.val h)
      have h := hrew (embR j s.1 hs_nex)
      simp only [embR, Pi.single_eq_of_ne hne_s, hcj, zero_mul, add_zero, hβ] at h
      simp only [linA, A_S, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hcj, zero_mul, zero_add]
      exact h.symm
    have hc0 : c = 0 := hlinA_inj (hlin0.trans (by funext s; simp [linA]))
    have haj := hrew (embAj j)
    simp only [Pi.single_eq_same, hc0, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, hβ] at haj
    exact absurd haj (by decide)
  -- Step 6: If for ANY `j : Fin t`, `E_sw j j` splits `B_set (E_sw j)`, swap `0 ↔ j` and DONE!
  by_cases hex_sw : ∃ j : Fin t, SplitsB (E_sw j) (E_sw j j)
  · rcases hex_sw with ⟨j, hj⟩
    rcases swap_col_zero (by omega : 0 < t) L r (a_sw j) (ha_sw_inj j) (ha_sw_r j) (hIndep_sw j) j hj with
      ⟨a', ha'_inj, ha'r, hIndep', hsp'⟩
    exact ⟨r, a', ha'_inj, ha'r, hIndep', hsp'⟩
  -- Step 7: Otherwise, for ALL `j : Fin t`, `q₀ ∈ S_set (E_sw j)` ⇒ `Q_x|_S = 0` and `Q_x (a j) = 0`!
  rcases hlinA_bij.2 (fun s : S_set E => Q_x s.1.1) with ⟨γ, hγ⟩
  have hQ_aj_zero : ∀ j : Fin t, γ j = 0 ∧
      (∑ i ∈ Finset.univ.erase j, γ i * (L.adj (a j) (a i) + L.adj (a j) r + d i)) + Q_x (a j) = 0 := fun j => by
    -- Since `¬ SplitsB (E_sw j) (E_sw j j)` and `q₁ ∈ B_set (E_sw j)` and `E_sw j j q₀ ≠ E_sw j j q₁`,
    -- we MUST have `q₀ ∈ S_set (E_sw j)`!
    have hq₀S : embR j q₀ hq₀_nex ∈ S_set (E_sw j) := by
      by_contra hnotS
      have hq₀B' : embR j q₀ hq₀_nex ∈ B_set (E_sw j) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩
      apply hex_sw
      refine ⟨j, ?_⟩
      have hne_val : E_sw j j (embR j q₀ hq₀_nex) ≠ E_sw j j (embR j q₁ hq₁_nex) := by
        intro heq
        have hq01 : Q_x q₀.1 = Q_x q₁.1 := by
          simp only [Q_x]; rw [← hq₀_Q, ← hq₁_Q] at *
          have : L.adj q₀.1 x.1 + L.adj q₀.1 r = L.adj q₁.1 x.1 + L.adj q₁.1 r := by
            simpa [E_sw, embR, a_sw] using heq
          simp only [this]
        rw [hq₀_Q, hq₁_Q] at hq01; exact absurd hq01 (by decide)
      have h01 : E_sw j j (embR j q₀ hq₀_nex) = 0 ∨ E_sw j j (embR j q₀ hq₀_nex) = 1 :=
        (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _
      rcases h01 with h0 | h1
      · have hq1_1 : E_sw j j (embR j q₁ hq₁_nex) = 1 := by
          have hz : ∀ u v : ZMod 2, u ≠ v → u = 0 → v = 1 := by decide
          exact hz _ _ hne_val h0
        exact ⟨⟨embR j q₁ hq₁_nex, hq₁_B_sw j, hq1_1⟩, ⟨embR j q₀ hq₀_nex, hq₀B', h0⟩⟩
      · have hq1_0 : E_sw j j (embR j q₁ hq₁_nex) = 0 := by
          have hz : ∀ u v : ZMod 2, u ≠ v → u = 1 → v = 0 := by decide
          exact hz _ _ hne_val h1
        exact ⟨⟨embR j q₀ hq₀_nex, hq₀B', h1⟩, ⟨embR j q₁ hq₁_nex, hq₁_B_sw j, hq1_0⟩⟩
    rcases (mem_S_set_iff (E_sw j) (embR j q₀ hq₀_nex)).mp hq₀S with ⟨c, α, hsing⟩
    let β : ZMod 2 := α + (∑ i ∈ Finset.univ.erase j, c i * d i) + c j * c₀
    have hrew : ∀ q : R_sw j, Pi.single (M := fun _ => ZMod 2) (embR j q₀ hq₀_nex) (1 : ZMod 2) q =
        (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r + d i)) +
        c j * Q_x q.1 + β := fun q => by
      have hq := hsing q
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hq
      have h1 : (∑ i ∈ Finset.univ.erase j, c i * E_sw j i q) =
          ∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r) :=
        Finset.sum_congr rfl fun i hi => by simp [E_sw, a_sw, Finset.ne_of_mem_erase hi]
      have h2 : E_sw j j q = L.adj q.1 x.1 + L.adj q.1 r := by simp [E_sw, a_sw]
      rw [h1, h2] at hq
      have hsum : (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r + d i)) =
          (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r)) +
          ∑ i ∈ Finset.univ.erase j, c i * d i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hq]
      calc
        c j * (L.adj q.1 x.1 + L.adj q.1 r) +
            (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r)) + α
          = (c j * (L.adj q.1 x.1 + L.adj q.1 r) +
              (∑ i ∈ Finset.univ.erase j, c i * (L.adj q.1 (a i) + L.adj q.1 r)) + α) +
            ((∑ i ∈ Finset.univ.erase j, c i * d i) + (∑ i ∈ Finset.univ.erase j, c i * d i)) +
            (c j * c₀ + c j * c₀) := by rw [char2_add_self, char2_add_self]; ring
        _ = _ := by ring
    have hne_10 : embR j q₁ hq₁_nex ≠ embR j q₀ hq₀_nex := fun h => by
      have : q₁ = q₀ := Subtype.ext (congrArg (Subtype.val : R_sw j → V) h)
      rw [this, hq₀_Q] at hq₁_Q; exact absurd hq₁_Q (by decide)
    have hβ : β = 0 := by
      have h1 := hrew (embR j q₁ hq₁_nex)
      have hs0 : (∑ i ∈ Finset.univ.erase j, c i * (L.adj q₁.1 (a i) + L.adj q₁.1 r + d i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : L.adj q₁.1 (a i) + L.adj q₁.1 r = d i := hE_const_B i q₁ hq₁_B
          rw [this, char2_add_self, mul_zero]
      simpa [embR, Pi.single_eq_of_ne hne_10, hs0, hq₁_Q] using h1.symm
    have hcj : c j = 1 := by
      have h0 := hrew (embR j q₀ hq₀_nex)
      have hs0 : (∑ i ∈ Finset.univ.erase j, c i * (L.adj q₀.1 (a i) + L.adj q₀.1 r + d i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : L.adj q₀.1 (a i) + L.adj q₀.1 r = d i := hE_const_B i q₀ hq₀_B
          rw [this, char2_add_self, mul_zero]
      simpa [embR, Pi.single_eq_same, hs0, hq₀_Q, hβ] using h0.symm
    -- Compare on `S_set E`: `linA (Function.update c j 0) = linA γ`!
    let c' : Fin t → ZMod 2 := fun i => if i = j then 0 else c i
    have hlin_eq : linA c' = linA γ := funext fun s => by
      have hs_nex : s.1 ≠ x := fun h => (Finset.mem_sdiff.mp hxB).2 (h ▸ s.2)
      have hne_s0 : embR j s.1 hs_nex ≠ embR j q₀ hq₀_nex := fun h =>
        (Finset.mem_sdiff.mp hq₀_B).2 ((Subtype.ext (congrArg (Subtype.val : R_sw j → V) h) : s.1 = q₀) ▸ s.2)
      have h := hrew (embR j s.1 hs_nex)
      simp only [embR, Pi.single_eq_of_ne hne_s0, hcj, one_mul, hβ, add_zero] at h
      have hγs : linA γ s = Q_x s.1.1 := congrFun hγ s
      rw [hγs]
      simp only [linA, A_S]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [c', ↓reduceIte, zero_mul, zero_add]
      have hsum_er : (∑ i ∈ Finset.univ.erase j, (if i = j then (0 : ZMod 2) else c i) * (E i s.1 + d i)) =
          ∑ i ∈ Finset.univ.erase j, c i * (L.adj s.1.1 (a i) + L.adj s.1.1 r + d i) :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi, E]
      rw [hsum_er]
      have hz : ∀ u v : ZMod 2, 0 = u + v → u = v := by decide
      exact hz _ _ h
    have hc'_eq : c' = γ := hlinA_inj hlin_eq
    have hγj : γ j = 0 := by have := congrFun hc'_eq j; simpa [c'] using this.symm
    have hγ_other : ∀ i ∈ Finset.univ.erase j, c i = γ i := fun i hi => by
      have := congrFun hc'_eq i; simpa [c', Finset.ne_of_mem_erase hi] using this
    refine ⟨hγj, ?_⟩
    have hne_aj0 : embAj j ≠ embR j q₀ hq₀_nex := fun h => q₀.2.2 j (congrArg Subtype.val h).symm
    have haj := hrew (embAj j)
    simp only [embAj, Pi.single_eq_of_ne hne_aj0, hcj, one_mul, hβ, add_zero] at haj
    have hsum_eq : (∑ i ∈ Finset.univ.erase j, γ i * (L.adj (a j) (a i) + L.adj (a j) r + d i)) =
        ∑ i ∈ Finset.univ.erase j, c i * (L.adj (a j) (a i) + L.adj (a j) r + d i) :=
      Finset.sum_congr rfl fun i hi => by rw [hγ_other i hi]
    rw [hsum_eq]
    exact haj.symm
  -- Thus `γ = 0`, so `Q_x (a j) = 0` for ALL `j : Fin t`, forcing `d j + L.adj (a j) r = δ_deg + 1`!
  have hγ_zero : ∀ j : Fin t, γ j = 0 := fun j => (hQ_aj_zero j).1
  have hconst_dj : ∀ j : Fin t, d j + L.adj (a j) r = δ_deg + 1 := fun j => by
    have hQj : Q_x (a j) = 0 := by
      have h := (hQ_aj_zero j).2
      simpa [hγ_zero] using h
    have hcomp := L.complete (a j) x.1 (x.2.2 j).symm
    have hdx : L.adj x.1 (a j) + L.adj x.1 r = d j := hE_const_B j x hxB
    have hcalc : Q_x (a j) = (L.adj (a j) x.1 + L.adj x.1 (a j)) + (L.adj x.1 (a j) + L.adj x.1 r) +
        L.adj (a j) r + δ_deg := by
      simp only [Q_x, c₀]
      calc
        L.adj (a j) x.1 + L.adj (a j) r + (L.adj x.1 r + δ_deg)
          = L.adj (a j) x.1 + (L.adj x.1 (a j) + L.adj x.1 (a j)) + L.adj x.1 r + L.adj (a j) r + δ_deg := by
            rw [char2_add_self]; ring
        _ = _ := by ring
    rw [hcomp, hdx] at hcalc
    rw [hcalc] at hQj
    have hz : ∀ u v w : ZMod 2, 1 + u + v + w = 0 → u + v = w + 1 := by decide
    exact hz (d j) (L.adj (a j) r) δ_deg hQj
  -- Step 8: Since `t ≥ 2`, `j₀ = 0` and `j₁ = 1` satisfy `A'(1, a 0) + A'(0, a 1) = 1`,
  -- so for `{j, k} = {0, 1}` with `A'(k, a j) = 1`, column `E_sw j k` splits `B_set (E_sw j)`!
  let j₀ : Fin t := ⟨0, by omega⟩
  let j₁ : Fin t := ⟨1, by omega⟩
  have hj01 : j₀ ≠ j₁ := by intro h; have := congrArg Fin.val h; simp [j₀, j₁] at this
  have hsum1 : (L.adj (a j₀) (a j₁) + L.adj (a j₀) r + d j₁) +
      (L.adj (a j₁) (a j₀) + L.adj (a j₁) r + d j₀) = 1 := by
    have hcomp := L.complete (a j₀) (a j₁) (fun h => hj01 (ha_inj h))
    have hc0 := hconst_dj j₀
    have hc1 := hconst_dj j₁
    calc
      (L.adj (a j₀) (a j₁) + L.adj (a j₀) r + d j₁) + (L.adj (a j₁) (a j₀) + L.adj (a j₁) r + d j₀)
        = (L.adj (a j₀) (a j₁) + L.adj (a j₁) (a j₀)) + (d j₀ + L.adj (a j₀) r) + (d j₁ + L.adj (a j₁) r) := by ring
      _ = 1 + (δ_deg + 1) + (δ_deg + 1) := by rw [hcomp, hc0, hc1]
      _ = 1 + ((δ_deg + 1) + (δ_deg + 1)) := by ring
      _ = 1 := by rw [char2_add_self, add_zero]
  have hex_jk : ∃ (j k : Fin t), j ≠ k ∧ L.adj (a j) (a k) + L.adj (a j) r + d k = 1 := by
    by_cases h0 : L.adj (a j₀) (a j₁) + L.adj (a j₀) r + d j₁ = 1
    · exact ⟨j₀, j₁, hj01, h0⟩
    · have h0' : L.adj (a j₀) (a j₁) + L.adj (a j₀) r + d j₁ = 0 := by
        have hz : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
        exact hz _ h0
      rw [h0', zero_add] at hsum1
      exact ⟨j₁, j₀, hj01.symm, hsum1⟩
  rcases hex_jk with ⟨j, k, hjk, hjk1⟩
  have hsp_k : SplitsB (E_sw j) (E_sw j k) := by
    have hval_q1 : E_sw j k (embR j q₁ hq₁_nex) = d k := by
      simpa [E_sw, embR, a_sw, hjk.symm] using hE_const_B k q₁ hq₁_B
    have hval_aj : E_sw j k (embAj j) = d k + 1 := by
      have h1 : E_sw j k (embAj j) = L.adj (a j) (a k) + L.adj (a j) r := by
        simp [E_sw, embAj, a_sw, hjk.symm]
      rw [h1]
      have hz : ∀ u v : ZMod 2, u + v = 1 → u = v + 1 := by decide
      exact hz _ _ hjk1
    have hd01 : d k = 0 ∨ d k = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (d k)
    rcases hd01 with hdk0 | hdk1
    · exact ⟨⟨embAj j, haj_B_sw j, by simp [hval_aj, hdk0]⟩,
             ⟨embR j q₁ hq₁_nex, hq₁_B_sw j, by simp [hval_q1, hdk0]⟩⟩
    · exact ⟨⟨embR j q₁ hq₁_nex, hq₁_B_sw j, by simp [hval_q1, hdk1]⟩,
             ⟨embAj j, haj_B_sw j, by simp [hval_aj, hdk1, char2_add_self]⟩⟩
  rcases swap_col_zero (by omega : 0 < t) L r (a_sw j) (ha_sw_inj j) (ha_sw_r j) (hIndep_sw j) k hsp_k with
    ⟨a', ha'_inj, ha'r, hIndep', hsp'⟩
  exact ⟨r, a', ha'_inj, ha'r, hIndep', hsp'⟩

end Lemma2b

/-! ## Section 5: Headline Theorem 1.3 Odd (`conjd_e2_eq_1_odd`) -/

section Theorem13Odd

/-- **Theorem 1.3 (Odd $N$):** For EVERY integer $t \ge 2$ (i.e. every odd $N = 2t + 5 \ge 9$,
with $e_1 = 2t + 1$, $e_2 = 1$) and EVERY tournament $L$ on `Fin (2 * t + 5)`,
the $e_2 = 1$ bilinear-form matrix `biformMat L w (2t + 1) 1` has **nonzero determinant**
over BOTH the characteristic-2 generic function field $\mathbb{F}_2(w_1,\dots,w_N)$ AND
the characteristic-0 rational function field $\mathbb{Q}(w_1,\dots,w_N)$.

Combined with `conjd_e2_eq_1_even` in `LaurentCoalescing.lean`, this proves **Theorem 1.3**
(Conjecture D at $e_2 = 1$) for ALL $N \ge 6$ (except the $N = 7$ small case already verified
by finite enumeration), with zero `sorry` and zero `native_decide`. -/
theorem conjd_e2_eq_1_odd {t : ℕ} (ht : 2 ≤ t) (L : Tournament (Fin (2 * t + 5))) :
    (biformMat L (genNodes (2 * t + 5) (ZMod 2)) (2 * t + 1) 1).det ≠ 0 ∧
    (biformMat L (genNodes (2 * t + 5) ℚ) (2 * t + 1) 1).det ≠ 0 := by
  -- Step 1: Extract `(r, a : Fin t → Fin (2t + 5))` via Lemma 2b (`extract_odd_partition`)!
  rcases extract_odd_partition ht (Fintype.card_fin (2 * t + 5)) L with
    ⟨r, a, ha_inj, har, hIndep, hsp⟩
  let V := Fin (2 * t + 5)
  let R := {v : V // v ≠ r ∧ ∀ i : Fin t, v ≠ a i}
  let E : Fin t → R → ZMod 2 := fun i q => L.adj q.1 (a i) + L.adj q.1 r
  have hcardR : t + 3 ≤ Fintype.card R := by
    let S_del : Finset V := insert r (Finset.univ.image a)
    have hS_card : S_del.card = t + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [har]),
        Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
    have hR_eq : Fintype.card R = (Finset.univ \ S_del).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp [S_del, eq_comm]
    rw [hR_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hS_card]
    omega
  -- Step 2: Apply Lemma 5 (`det_Kmat_ne_zero`) to get char-2 nodes `wR : R → K0` with `(KmatSq wR E 0).det ≠ 0`!
  rcases det_Kmat_ne_zero t (by omega) hcardR E hIndep hsp with
    ⟨K0, _, _, wR, hwR, hKdet⟩
  -- Step 3: Transport to `V_rem = {v : V // ∀ i, v ≠ a i}` and apply `odd_final_wr_infty`!
  let V_rem := {v : V // ∀ i : Fin t, v ≠ a i}
  let r_rem : V_rem := ⟨r, fun i => (har i).symm⟩
  let L_rem : Tournament V_rem := inducedTournament L (fun v => ∀ i : Fin t, v ≠ a i)
  let R' := {v : V_rem // v ≠ r_rem}
  let eR : R' ≃ R :=
    { toFun := fun q => ⟨q.1.1, fun h => q.2 (Subtype.ext h), q.1.2⟩
      invFun := fun q => ⟨⟨q.1, q.2.2⟩, fun h => q.2.1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ind_rem : Fin t → V_rem → ZMod 2 :=
    fun i q => if q.1 = r then 0 else L.adj q.1 (a i) + L.adj q.1 r
  have hind_r : ∀ i : Fin t, ind_rem i r_rem = 0 := fun i => by simp [ind_rem, r_rem]
  have hKdet' : (KmatSq (wR ∘ eR) (fun i (q : R') => ind_rem i q.1) ⟨0, by omega⟩).det ≠ 0 := by
    have hEq : KmatSq (wR ∘ eR) (fun i (q : R') => ind_rem i q.1) ⟨0, by omega⟩ =
        KmatSq wR E ⟨0, by omega⟩ := by
      ext i j
      simp only [KmatSq, Kmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.coe_fn_symm_mk, Matrix.of_apply]
      refine Fin.lastCases ?_ (fun c => ?_) j
      · simp only [Fin.lastCases_last]
        rw [← Equiv.sum_comp eR]
        refine Finset.sum_congr rfl fun q _ => by
          have hqr : q.1.1 ≠ r := fun h => q.2 (Subtype.ext h)
          rw [lagWt_reindex eR wR q]; simp [ind_rem, hqr, E, eR]
      · simp only [Fin.lastCases_castSucc]
        rw [← Equiv.sum_comp eR]
        refine Finset.sum_congr rfl fun q _ => by
          have hqr : q.1.1 ≠ r := fun h => q.2 (Subtype.ext h)
          rw [lagWt_reindex eR wR q]; simp [ind_rem, hqr, E, eR]
    rwa [hEq]
  rcases odd_final_wr_infty L_rem r_rem ⟨0, by omega⟩ ind_rem hind_r (wR ∘ eR) (hwR.comp eR.injective) hKdet' with
    ⟨w_rem, hw_rem, hdet_rem⟩
  -- Step 4: Coalesce `a 1, ..., a (t - 1)` into `r` on `V1 = {v : V // v ≠ a 0}` via `oddGenBordered_multi_coalesce_aux`!
  let a0 : V := a ⟨0, by omega⟩
  have ha0r : a0 ≠ r := har ⟨0, by omega⟩
  let V1 := {v : V // v ≠ a0}
  let r1 : V1 := ⟨r, ha0r.symm⟩
  let L1 : Tournament V1 := inducedTournament L (fun v => v ≠ a0)
  let Sar0 : V1 → ZMod 2 := fun q => if q = r1 then 0 else L.adj q.1 a0 + L.adj q.1 r
  let a_tail : Fin (t - 1) → V1 := fun i =>
    ⟨a ⟨i.1 + 1, by omega⟩, fun h => by
      have := ha_inj h
      have := congrArg Fin.val this
      simp at this⟩
  have ha_tail_inj : Function.Injective a_tail := fun i j h => by
    have h1 := congrArg Fin.val (ha_inj (congrArg Subtype.val h))
    dsimp only at h1
    exact Fin.ext (by omega)
  have ha_tail_r : ∀ i : Fin (t - 1), a_tail i ≠ r1 := fun i h =>
    har ⟨i.1 + 1, by omega⟩ (congrArg Subtype.val h)
  let V_rem1 := {v : V1 // ∀ i : Fin (t - 1), v ≠ a_tail i}
  let eV : V_rem1 ≃ V_rem :=
    { toFun := fun q => ⟨q.1.1, fun i => by
        by_cases hi0 : i.1 = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi]; exact q.1.2
        · intro h
          exact q.2 ⟨i.1 - 1, by omega⟩ (Subtype.ext (by
            have : (⟨i.1 - 1 + 1, by omega⟩ : Fin t) = i := Fin.ext (by dsimp only; omega)
            simpa [a_tail, this] using h))⟩
      invFun := fun q => ⟨⟨q.1, q.2 ⟨0, by omega⟩⟩, fun i h => q.2 ⟨i.1 + 1, by omega⟩ (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- Map `Fin ((t - 1) + 1) ≃ Fin t` sending `castAdd 1 i ↦ i + 1` and `natAdd (t - 1) 0 ↦ 0`!
  let eK : Fin ((t - 1) + 1) ≃ Fin t :=
    { toFun := Fin.addCases (fun i => ⟨i.1 + 1, by omega⟩) (fun _ => ⟨0, by omega⟩)
      invFun := fun i => if hi : i.1 = 0 then Fin.natAdd (t - 1) 0 else Fin.castAdd 1 ⟨i.1 - 1, by omega⟩
      left_inv := fun x => by
        refine Fin.addCases (fun i => ?_) (fun c => ?_) x
        · simp only [Fin.addCases_left, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel, Fin.eta]
        · have hc0 : c = 0 := Fin.ext (by omega)
          subst hc0
          simp only [Fin.addCases_right, ↓reduceDIte]
      right_inv := fun i => by
        by_cases hi : i.1 = 0
        · simp only [dif_pos hi, Fin.addCases_right]; exact Fin.ext hi.symm
        · simp only [dif_neg hi, Fin.addCases_left]; exact Fin.ext (by dsimp only; omega) }
  have hd_sub : (2 * t - 1) - (t - 1) = t := by omega
  have hwit1 : ∃ (K1 : Type) (_ : Field K1) (_ : CharP K1 2) (w1 : V_rem1 → K1),
      Function.Injective w1 ∧
      (oddGenBorderedMat (inducedTournament L1 (fun v => ∀ i : Fin (t - 1), v ≠ a_tail i)) w1
        ((2 * t - 1) - (t - 1)) ((t - 1) + 1) ⟨r1, fun i => (ha_tail_r i).symm⟩
        (Fin.addCases
          (fun i q => if q.1 = r1 then 0 else L1.adj q.1 (a_tail i) + L1.adj q.1 r1)
          (fun _ q => Sar0 q.1))
        (fun q => Sar0 q.1)).det ≠ 0 := by
    refine ⟨RatFunc K0, inferInstance, inferInstance, w_rem ∘ eV, hw_rem.comp eV.injective, ?_⟩
    rw [hd_sub]
    have hEq := oddGenBorderedMat_det_congr eV (d := t) eK
      (inducedTournament L1 (fun v => ∀ i : Fin (t - 1), v ≠ a_tail i)) L_rem (fun _ _ => rfl) w_rem
      ⟨r1, fun i => (ha_tail_r i).symm⟩ r_rem rfl
      (Fin.addCases
        (fun i q => if q.1 = r1 then 0 else L1.adj q.1 (a_tail i) + L1.adj q.1 r1)
        (fun _ q => Sar0 q.1))
      ind_rem
      (fun c q => by
        have hr_iff : (q.1 = r1) ↔ ((eV q).1 = r) := by
          constructor <;> intro h
          · exact congrArg Subtype.val h
          · exact Subtype.ext h
        refine Fin.addCases (fun i => ?_) (fun c' => ?_) c
        · simp only [Fin.addCases_left, eK, Equiv.coe_fn_mk, ind_rem]
          by_cases hq : q.1 = r1
          · rw [if_pos hq, if_pos (hr_iff.mp hq)]
          · rw [if_neg hq, if_neg (mt hr_iff.mpr hq)]; rfl
        · simp only [Fin.addCases_right, eK, Equiv.coe_fn_mk, Sar0, ind_rem]
          by_cases hq : q.1 = r1
          · rw [if_pos hq, if_pos (hr_iff.mp hq)]
          · rw [if_neg hq, if_neg (mt hr_iff.mpr hq)]; rfl)
      (fun q => Sar0 q.1) (ind_rem ⟨0, by omega⟩)
      (fun q => by
        have hr_iff : (q.1 = r1) ↔ ((eV q).1 = r) := by
          constructor <;> intro h
          · exact congrArg Subtype.val h
          · exact Subtype.ext h
        simp only [Sar0, ind_rem]
        by_cases hq : q.1 = r1
        · rw [if_pos hq, if_pos (hr_iff.mp hq)]
        · rw [if_neg hq, if_neg (mt hr_iff.mpr hq)]; rfl)
    rwa [hEq]
  rcases oddGenBordered_multi_coalesce_aux (t - 1) L1 r1 (2 * t - 1) 1 (by omega)
      (fun _ => Sar0) Sar0 a_tail ha_tail_inj ha_tail_r hwit1 with
    ⟨K1, _, _, w1, hw1, hdet1⟩
  -- Step 5: Undo the initial coalescence `a 0 → r` via `oddBordered_step1_coalesce`!
  rcases oddBordered_step1_coalesce (by rw [Fintype.card_fin]; omega) L ha0r (by omega : 1 ≤ 2 * t) w1 hw1 hdet1 with
    ⟨w2, hw2, hdet2⟩
  -- Step 6: Lift char-2 witness to `GenField (2t + 5) (ZMod 2)` and then to `biformMat` over `ZMod 2` and `ℚ`!
  have hodd_gen := oddBordered_gen_of_char2_witness (d := 2 * t) L
    ⟨RatFunc K1, inferInstance, inferInstance, w2, hw2, hdet2⟩
  exact biform_nondeg_of_oddBordered_det_ne_zero (by omega : 1 ≤ 2 * t + 1) (by omega) L hodd_gen

end Theorem13Odd

end Harborth.Paper2

