/-
Paper 1 — Theorem 2.1: General Transitive Unbalanced Local Detector
===================================================================
Proves over ANY field K (arbitrary characteristic), for ANY N ≥ 3,
ANY N pairwise distinct nodes w : Fin N → K, and ANY e₁, e₂ ∈ ℕ with
e₁ + e₂ + 3 = N, that the transitive tournament bilinear form
  B(f, g) = ∑_{p < q} λ_p λ_q (w_p - w_q) f(w_p, w_q) g(w_q, w_p)
is non-degenerate on bivariate polynomials of bidegree ≤ (e₁, e₂).

Zero `sorry`, zero custom axioms.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped BigOperators
open Polynomial Finset Classical

namespace Harborth.Paper1

section Lagrange

variable {K : Type*} [Field K] {N : ℕ}

/-- The nodal polynomial `∏_{r ≠ p} (X - w_r)`. -/
noncomputable def nodal (w : Fin N → K) (p : Fin N) : K[X] :=
  ∏ r ∈ Finset.univ.erase p, (X - C (w r))

/-- The Lagrange weight `λ_p = (∏_{r ≠ p} (w_p - w_r))⁻¹`. -/
noncomputable def lagrangeWeight (w : Fin N → K) (p : Fin N) : K :=
  (∏ r ∈ Finset.univ.erase p, (w p - w r))⁻¹

lemma nodal_eval (w : Fin N → K) (p : Fin N) (x : K) :
    (nodal w p).eval x = ∏ r ∈ Finset.univ.erase p, (x - w r) := by
  simp [nodal, eval_prod]

lemma nodal_eval_self_ne_zero {w : Fin N → K} (hw : Function.Injective w) (p : Fin N) :
    (nodal w p).eval (w p) ≠ 0 := by
  rw [nodal_eval]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro r hr
  have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
  exact sub_ne_zero.mpr (fun h => hrp (hw h.symm))

lemma nodal_eval_ne {w : Fin N → K} {p q : Fin N} (hpq : q ≠ p) :
    (nodal w p).eval (w q) = 0 := by
  rw [nodal_eval]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ q⟩) (sub_self _)

lemma lagrangeWeight_ne_zero {w : Fin N → K} (hw : Function.Injective w) (p : Fin N) :
    lagrangeWeight w p ≠ 0 := by
  unfold lagrangeWeight
  refine inv_ne_zero ?_
  have h := nodal_eval_self_ne_zero hw p
  rwa [nodal_eval] at h

lemma lagrangeWeight_mul_nodal_eval {w : Fin N → K} (hw : Function.Injective w) (p q : Fin N) :
    lagrangeWeight w p * (nodal w p).eval (w q) = if q = p then 1 else 0 := by
  by_cases hqp : q = p
  · subst hqp
    rw [if_pos rfl, lagrangeWeight, nodal_eval, inv_mul_cancel₀]
    have h := nodal_eval_self_ne_zero hw q
    rwa [nodal_eval] at h
  · rw [if_neg hqp, nodal_eval_ne hqp, mul_zero]

lemma nodal_monic (w : Fin N → K) (p : Fin N) : (nodal w p).Monic :=
  monic_prod_of_monic _ _ (fun r _ => monic_X_sub_C (w r))

lemma nodal_natDegree (w : Fin N → K) (p : Fin N) : (nodal w p).natDegree = N - 1 := by
  unfold nodal
  rw [natDegree_prod_of_monic _ _ (fun r _ => monic_X_sub_C (w r))]
  simp [Finset.card_erase_of_mem, Finset.card_univ]

lemma nodal_coeff_top (w : Fin N → K) (p : Fin N) : (nodal w p).coeff (N - 1) = 1 := by
  rw [← nodal_natDegree w p]
  exact (nodal_monic w p).leadingCoeff

/-- A polynomial of degree `< N` vanishing at `N` distinct nodes is zero. -/
lemma eq_zero_of_eval_eq_zero {w : Fin N → K} (hw : Function.Injective w)
    {P : K[X]} (hdeg : P.natDegree < N) (heval : ∀ p : Fin N, P.eval (w p) = 0) :
    P = 0 := by
  by_contra hP
  have hsub : Finset.image w Finset.univ ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (heval p))
  have hcard1 : (Finset.image w Finset.univ).card = N := by
    rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
  have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' P)
  have hle : N ≤ P.natDegree := hcard1 ▸ (Finset.card_le_card hsub).trans hcard2
  omega

/-- Exact Lagrange interpolation on `Fin N` nodes. -/
lemma lagrange_interp_eq {w : Fin N → K} (hw : Function.Injective w)
    (hN : 1 ≤ N) {P : K[X]} (hdeg : P.natDegree ≤ N - 1) :
    P = ∑ p : Fin N, C (P.eval (w p) * lagrangeWeight w p) * nodal w p := by
  set Q : K[X] := ∑ p : Fin N, C (P.eval (w p) * lagrangeWeight w p) * nodal w p
  have hQdeg : Q.natDegree ≤ N - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro p _
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [nodal_natDegree]
  have hsubdeg : (P - Q).natDegree < N := by
    have h1 : (P - Q).natDegree ≤ max P.natDegree Q.natDegree := natDegree_sub_le P Q
    have h2 : max P.natDegree Q.natDegree ≤ N - 1 := max_le hdeg hQdeg
    omega
  have heval : ∀ q : Fin N, (P - Q).eval (w q) = 0 := by
    intro q
    simp only [eval_sub, sub_eq_zero, Q, eval_finsetSum, eval_mul, eval_C]
    have hterm : ∀ p : Fin N,
        P.eval (w p) * lagrangeWeight w p * (nodal w p).eval (w q) =
          if q = p then P.eval (w p) else 0 := by
      intro p
      rw [mul_assoc, lagrangeWeight_mul_nodal_eval hw p q]
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  exact sub_eq_zero.mp (eq_zero_of_eval_eq_zero hw hsubdeg heval)

/-- Top-coefficient identity: for `deg P ≤ N - 1`, `coeff_{N-1}(P) = ∑_p λ_p P(w_p)`. -/
lemma coeff_top_eq_sum_lagrange {w : Fin N → K} (hw : Function.Injective w)
    (hN : 1 ≤ N) {P : K[X]} (hdeg : P.natDegree ≤ N - 1) :
    P.coeff (N - 1) = ∑ p : Fin N, lagrangeWeight w p * P.eval (w p) := by
  conv_lhs => rw [lagrange_interp_eq hw hN hdeg]
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [coeff_C_mul, nodal_coeff_top, mul_one, mul_comm]

/-- Lagrange vanishing identity: for `deg P ≤ N - 2`, `∑_p λ_p P(w_p) = 0`. -/
lemma sum_lagrange_eq_zero {w : Fin N → K} (hw : Function.Injective w)
    (hN : 2 ≤ N) {P : K[X]} (hdeg : P.natDegree ≤ N - 2) :
    ∑ p : Fin N, lagrangeWeight w p * P.eval (w p) = 0 := by
  have hdeg' : P.natDegree ≤ N - 1 := by omega
  rw [← coeff_top_eq_sum_lagrange hw (by omega) hdeg']
  exact coeff_eq_zero_of_natDegree_lt (by omega)

end Lagrange

section TransitiveDetector

variable {K : Type*} [Field K]

/-- Bivariate polynomial of bidegree `≤ (e₁, e₂)`, represented by its coefficient matrix. -/
abbrev BivPoly (K : Type*) (e1 e2 : ℕ) := Fin (e1 + 1) → Fin (e2 + 1) → K

/-- Evaluation of `f ∈ P_{e₁,e₂}` at `(x, y)`. -/
def evalBiv {e1 e2 : ℕ} (f : BivPoly K e1 e2) (x y : K) : K :=
  ∑ i : Fin (e1 + 1), ∑ j : Fin (e2 + 1), f i j * x ^ (i : ℕ) * y ^ (j : ℕ)

/-- Fixing the second variable `y` gives a univariate polynomial `f(X, y)` of degree `≤ e₁`. -/
noncomputable def sliceX {e1 e2 : ℕ} (f : BivPoly K e1 e2) (y : K) : K[X] :=
  ∑ i : Fin (e1 + 1), C (∑ j : Fin (e2 + 1), f i j * y ^ (j : ℕ)) * X ^ (i : ℕ)

/-- Fixing the first variable `x` gives a univariate polynomial `f(x, Y)` of degree `≤ e₂`. -/
noncomputable def sliceY {e1 e2 : ℕ} (f : BivPoly K e1 e2) (x : K) : K[X] :=
  ∑ j : Fin (e2 + 1), C (∑ i : Fin (e1 + 1), f i j * x ^ (i : ℕ)) * X ^ (j : ℕ)

lemma sliceX_eval {e1 e2 : ℕ} (f : BivPoly K e1 e2) (x y : K) :
    (sliceX f y).eval x = evalBiv f x y := by
  simp only [sliceX, evalBiv, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma sliceY_eval {e1 e2 : ℕ} (f : BivPoly K e1 e2) (x y : K) :
    (sliceY f x).eval y = evalBiv f x y := by
  simp only [sliceY, evalBiv, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

lemma sliceX_natDegree_le {e1 e2 : ℕ} (f : BivPoly K e1 e2) (y : K) :
    (sliceX f y).natDegree ≤ e1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.lt_succ_iff.mp i.isLt))

lemma sliceY_natDegree_le {e1 e2 : ℕ} (f : BivPoly K e1 e2) (x : K) :
    (sliceY f x).natDegree ≤ e2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.lt_succ_iff.mp j.isLt))

lemma sliceY_coeff {e1 e2 : ℕ} (f : BivPoly K e1 e2) (x : K) (j : Fin (e2 + 1)) :
    (sliceY f x).coeff (j : ℕ) = ∑ i : Fin (e1 + 1), f i j * x ^ (i : ℕ) := by
  simp only [sliceY, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    have hne : (j : ℕ) ≠ (b : ℕ) := fun h => hbj (Fin.ext h.symm)
    simp [hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Monomial basis element `X^i Y^j` in `BivPoly K e1 e2`. -/
def monoBiv {e1 e2 : ℕ} (i0 : Fin (e1 + 1)) (j0 : Fin (e2 + 1)) : BivPoly K e1 e2 :=
  fun i j => if i = i0 ∧ j = j0 then 1 else 0

lemma evalBiv_monoBiv {e1 e2 : ℕ} (i0 : Fin (e1 + 1)) (j0 : Fin (e2 + 1)) (x y : K) :
    evalBiv (monoBiv i0 j0) x y = x ^ (i0 : ℕ) * y ^ (j0 : ℕ) := by
  unfold evalBiv monoBiv
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ j0) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ i0) h

/-- The transitive tournament bilinear form `B(f, g)` on `P_{e₁, e₂}`. -/
noncomputable def transitiveForm {N e1 e2 : ℕ} (w : Fin N → K)
    (f g : BivPoly K e1 e2) : K :=
  ∑ p : Fin N, ∑ q : Fin N,
    if p < q then
      lagrangeWeight w p * lagrangeWeight w q * (w p - w q) *
        evalBiv f (w p) (w q) * evalBiv g (w q) (w p)
    else 0

/-- Helper: a polynomial vanishing at `k` distinct nodes with `natDegree < k` is zero. -/
private lemma poly_eq_zero_of_roots {S : Finset K} {P : K[X]}
    (hdeg : P.natDegree < S.card) (hzero : ∀ x ∈ S, P.eval x = 0) : P = 0 := by
  by_contra hP
  have hsub : S ⊆ P.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hzero x hx))
  have hle : S.card ≤ P.natDegree :=
    (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
  omega

/-- Step 3 helper: the polynomials `P_{a, e2-a}` span `K[X]_{≤ e2}`:
    if a linear functional `Φ : (Fin (e2+1) → K) → K` vanishes on every `P_{a, e2-a}`,
    then `Φ` vanishes on every standard basis vector `e_j` (equivalently `c_j = 0`). -/
private lemma vanish_of_basis_Pab {N e1 e2 : ℕ} (hsum : e1 + e2 + 3 = N)
    {w : Fin N → K} (hw : Function.Injective w)
    {R : Fin (e2 + 1) → K[X]}
    (hvan : ∀ a : ℕ, a ≤ e2 →
      let Pab : K[X] :=
        (∏ r ∈ Finset.univ.filter (fun r : Fin N => (r : ℕ) < a), (X - C (w r))) *
        (∏ s ∈ Finset.univ.filter (fun s : Fin N => N - (e2 - a) ≤ (s : ℕ)), (X - C (w s)))
      ∑ j : Fin (e2 + 1), C (Pab.coeff (j : ℕ)) * R j = 0) :
    ∀ j : Fin (e2 + 1), R j = 0 := by
  -- Define the `(e2+1)` polynomials `P_a` (for `a : Fin (e2+1)`), each of degree `e2`.
  let P_a : Fin (e2 + 1) → K[X] := fun a =>
    (∏ r ∈ Finset.univ.filter (fun r : Fin N => (r : ℕ) < (a : ℕ)), (X - C (w r))) *
    (∏ s ∈ Finset.univ.filter (fun s : Fin N => N - (e2 - (a : ℕ)) ≤ (s : ℕ)), (X - C (w s)))
  have hP_deg : ∀ a : Fin (e2 + 1), (P_a a).natDegree ≤ e2 := by
    intro a
    dsimp [P_a]
    refine (natDegree_mul_le).trans ?_
    have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin N => (r : ℕ) < (a : ℕ)),
        (X - C (w r))).natDegree = (a : ℕ) := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun r : Fin N => (r : ℕ) < (a : ℕ))).card = (a : ℕ) := by
        rw [show (Finset.univ.filter (fun r : Fin N => (r : ℕ) < (a : ℕ))) =
            Finset.image (fun x : Fin (a : ℕ) => (⟨x.1, by omega⟩ : Fin N)) Finset.univ by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hr; exact ⟨⟨r.1, hr⟩, rfl⟩
          · rintro ⟨x, rfl⟩; exact x.2]
        rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))]
        simp
      exact hcard
    have h2 : (∏ s ∈ Finset.univ.filter (fun s : Fin N => N - (e2 - (a : ℕ)) ≤ (s : ℕ)),
        (X - C (w s))).natDegree = e2 - (a : ℕ) := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun s : Fin N => N - (e2 - (a : ℕ)) ≤ (s : ℕ))).card =
          e2 - (a : ℕ) := by
        rw [show (Finset.univ.filter (fun s : Fin N => N - (e2 - (a : ℕ)) ≤ (s : ℕ))) =
            Finset.image (fun x : Fin (e2 - (a : ℕ)) =>
              (⟨N - (e2 - (a : ℕ)) + x.1, by omega⟩ : Fin N)) Finset.univ by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hs; refine ⟨⟨s.1 - (N - (e2 - (a : ℕ))), by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨x, rfl⟩; dsimp; omega]
        rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by
          have h' := congrArg Fin.val h; dsimp at h'; omega))]
        simp
      exact hcard
    rw [h1, h2]; omega
  -- Show `{P_a}` is linearly independent over `K` in `K[X]`, hence spans `K[X]_{≤ e2}`!
  -- Even simpler: prove every polynomial `Q` of `natDegree ≤ e2` is a `K`-linear combination of `P_a`,
  -- by induction on `k` from `0` to `e2`: first eliminate evaluations at `w 0, w 1, ..., w (e2 - 1)`!
  have hspan : ∀ Q : K[X], Q.natDegree ≤ e2 →
      ∃ c : Fin (e2 + 1) → K, Q = ∑ a : Fin (e2 + 1), C (c a) * P_a a := by
    -- Prove by induction on `k ≤ e2 + 1` that if `Q` vanishes at `w 0, ..., w (k-1)`?
    -- Better: by downward induction on `k` from `e2 + 1` down to `0`, any `Q` of `natDegree ≤ e2`
    -- vanishing at `w r` for all `r < k` is a linear combination of `P_a` with `a ≥ k`!
    -- Wait: for `k = e2`, `Q` vanishes at `w 0, ..., w (e2-1)`, and `P_{e2} = ∏_{r < e2} (X - w_r)`
    -- divides `Q`! Since `deg Q ≤ e2 = deg P_{e2}`, `Q = C c * P_{e2}`!
    -- And for step `k → k - 1`: if `Q` vanishes at `w 0, ..., w (k-2)`, subtract
    -- `C (Q.eval (w (k-1)) / (P_{k-1}).eval (w (k-1))) * P_{k-1}` — which vanishes at `w 0..w(k-1)`!!
    -- OMG THAT'S SO CLEAN!!
    have hind : ∀ m : ℕ, m ≤ e2 → ∀ Q : K[X], Q.natDegree ≤ e2 →
        (∀ r : Fin N, (r : ℕ) < e2 - m → Q.eval (w r) = 0) →
        ∃ c : Fin (e2 + 1) → K, Q = ∑ a : Fin (e2 + 1), C (c a) * P_a a := by
      intro m
      induction m with
      | zero =>
        intro _ Q hQdeg hQzero
        -- `Q` vanishes at all `r < e2`, and `P_{e2}` is monic of degree `e2` with roots `w 0..w(e2-1)`.
        let aTop : Fin (e2 + 1) := ⟨e2, Nat.lt_succ_self e2⟩
        have hPtop_eval : ∀ r : Fin N, (r : ℕ) < e2 → (P_a aTop).eval (w r) = 0 := by
          intro r hr
          simp only [P_a, aTop, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
          exact mul_eq_zero_of_left
            (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩) (sub_self _)) _
        -- At `r_top = e2 < N`, `P_a aTop` is nonzero!
        let rTop : Fin N := ⟨e2, by omega⟩
        have hPtop_ne : (P_a aTop).eval (w rTop) ≠ 0 := by
          simp only [P_a, aTop, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
          refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (Finset.prod_ne_zero_iff.mpr ?_)
          · intro r hr
            have hrlt : (r : ℕ) < e2 := (Finset.mem_filter.mp hr).2
            exact sub_ne_zero.mpr (fun h => by have := congrArg Fin.val (hw h); dsimp [rTop] at this; omega)
          · intro s hs
            have hsge : N - (e2 - e2) ≤ (s : ℕ) := (Finset.mem_filter.mp hs).2
            omega
        let coeffTop : K := Q.eval (w rTop) * ((P_a aTop).eval (w rTop))⁻¹
        have hdiff : Q - C coeffTop * P_a aTop = 0 := by
          refine poly_eq_zero_of_roots (S := Finset.image (fun x : Fin (e2 + 1) => w ⟨x.1, by omega⟩) Finset.univ) ?_ ?_
          · rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by
              have := congrArg Fin.val (hw h); simpa using this))]
            simp only [Finset.card_univ, Fintype.card_fin]
            have h1 := natDegree_sub_le Q (C coeffTop * P_a aTop)
            have h2 := (natDegree_C_mul_le coeffTop (P_a aTop)).trans (hP_deg aTop)
            omega
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
            simp only [eval_sub, eval_mul, eval_C]
            by_cases ht : (t : ℕ) < e2
            · rw [hQzero ⟨t.1, by omega⟩ (by simpa using ht), hPtop_eval ⟨t.1, by omega⟩ ht]
              ring
            · have hteq : t.1 = e2 := by omega
              have hfin : (⟨t.1, by omega⟩ : Fin N) = rTop := Fin.ext hteq
              rw [hfin]
              dsimp [coeffTop]
              rw [mul_assoc, inv_mul_cancel₀ hPtop_ne, mul_one, sub_self]
        refine ⟨fun a => if a = aTop then coeffTop else 0, ?_⟩
        rw [Finset.sum_eq_single aTop]
        · simp [sub_eq_zero.mp hdiff]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ aTop) h
      | succ m ih =>
        intro hm Q hQdeg hQzero
        let k : ℕ := e2 - (m + 1)
        let ak : Fin (e2 + 1) := ⟨k, by omega⟩
        let rk : Fin N := ⟨k, by omega⟩
        have hPak_ne : (P_a ak).eval (w rk) ≠ 0 := by
          simp only [P_a, ak, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
          refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (Finset.prod_ne_zero_iff.mpr ?_)
          · intro r hr
            have hrlt : (r : ℕ) < k := (Finset.mem_filter.mp hr).2
            exact sub_ne_zero.mpr (fun h => by have := congrArg Fin.val (hw h); dsimp [rk] at this; omega)
          · intro s hs
            have hsge : N - (e2 - k) ≤ (s : ℕ) := (Finset.mem_filter.mp hs).2
            exact sub_ne_zero.mpr (fun h => by have := congrArg Fin.val (hw h); dsimp [rk] at this; omega)
        let ck : K := Q.eval (w rk) * ((P_a ak).eval (w rk))⁻¹
        let Q' : K[X] := Q - C ck * P_a ak
        have hQ'deg : Q'.natDegree ≤ e2 :=
          (natDegree_sub_le _ _).trans (max_le hQdeg ((natDegree_C_mul_le _ _).trans (hP_deg ak)))
        have hQ'zero : ∀ r : Fin N, (r : ℕ) < e2 - m → Q'.eval (w r) = 0 := by
          intro r hr
          simp only [Q', eval_sub, eval_mul, eval_C]
          by_cases hrk : (r : ℕ) < k
          · rw [hQzero r (by omega)]
            have hPzero : (P_a ak).eval (w r) = 0 := by
              simp only [P_a, ak, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
              exact mul_eq_zero_of_left
                (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrk⟩) (sub_self _)) _
            rw [hPzero]; ring
          · have hreq : r = rk := Fin.ext (by dsimp [rk, k]; omega)
            rw [hreq]
            dsimp [ck]
            rw [mul_assoc, inv_mul_cancel₀ hPak_ne, mul_one, sub_self]
        rcases ih (by omega) Q' hQ'deg hQ'zero with ⟨c', hQ'eq⟩
        refine ⟨fun a => c' a + if a = ak then ck else 0, ?_⟩
        have hQ : Q = Q' + C ck * P_a ak := by simp [Q']
        rw [hQ, hQ'eq]
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ak]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ ak) h
    intro Q hQdeg
    exact hind e2 (le_refl e2) Q hQdeg (fun r hr => by omega)
  -- Apply `hspan` to `Q = X^j`!
  intro j0
  rcases hspan (X ^ (j0 : ℕ)) ((natDegree_X_pow_le _).trans (Nat.lt_succ_iff.mp j0.isLt)) with ⟨c, hXeq⟩
  have h1 : R j0 = ∑ j : Fin (e2 + 1), C ((X ^ (j0 : ℕ) : K[X]).coeff (j : ℕ)) * R j := by
    rw [Finset.sum_eq_single j0]
    · simp [coeff_X_pow]
    · intro b _ hbj
      have hne : (b : ℕ) ≠ (j0 : ℕ) := fun h => hbj (Fin.ext h)
      simp [coeff_X_pow, hne]
    · intro h; exact absurd (Finset.mem_univ j0) h
  rw [h1, hXeq]
  simp_rw [finsetSum_coeff, coeff_C_mul, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hpull : (∑ j : Fin (e2 + 1), C (c a) * C ((P_a a).coeff (j : ℕ)) * R j) =
      C (c a) * ∑ j : Fin (e2 + 1), C ((P_a a).coeff (j : ℕ)) * R j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hpull, hvan a.1 (Nat.lt_succ_iff.mp a.2), mul_zero]

/-- **Paper 1, Theorem 2.1 (General Transitive Unbalanced Local Detector).**
Over ANY field `K` (arbitrary characteristic), for ANY `N ≥ 3`, ANY `N` pairwise distinct
nodes `w : Fin N → K`, and ANY `e₁, e₂ ∈ ℕ` with `e₁ + e₂ + 3 = N`, if `f ∈ P_{e₁,e₂}`
satisfies `transitiveForm w f g = 0` for all `g ∈ P_{e₁,e₂}`, then `f = 0`. -/
theorem transitive_detector_nondegenerate {N e1 e2 : ℕ} (hsum : e1 + e2 + 3 = N)
    {w : Fin N → K} (hw : Function.Injective w)
    {f : BivPoly K e1 e2}
    (hker : ∀ g : BivPoly K e1 e2, transitiveForm w f g = 0) :
    f = 0 := by
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  -- Define `F j q := ∑_{p < q} λ_p w_p^j (w_p - w_q) f(w_p, w_q)`.
  let F : Fin (e2 + 1) → Fin N → K := fun j q =>
    ∑ p : Fin N, if p < q then
      lagrangeWeight w p * (w p) ^ (j : ℕ) * (w p - w q) * evalBiv f (w p) (w q)
    else 0
  -- From `hker (monoBiv i j)`: `∑_q λ_q w_q^i F j q = 0` for all `i : Fin (e1+1), j : Fin (e2+1)`.
  have hF_orth : ∀ (i : Fin (e1 + 1)) (j : Fin (e2 + 1)),
      ∑ q : Fin N, lagrangeWeight w q * (w q) ^ (i : ℕ) * F j q = 0 := by
    intro i j
    have h0 := hker (monoBiv i j)
    unfold transitiveForm at h0
    rw [Finset.sum_comm] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [evalBiv_monoBiv]; ring
    · ring
  -- Step 1: Define `R j` as the unique Lagrange interpolant of `F j` of degree `≤ N - 1`,
  -- and prove `R j` actually has `natDegree ≤ e2 + 1`!
  let R : Fin (e2 + 1) → K[X] := fun j =>
    ∑ q : Fin N, C (F j q * lagrangeWeight w q) * nodal w q
  have hR_eval : ∀ (j : Fin (e2 + 1)) (q : Fin N), (R j).eval (w q) = F j q := by
    intro j q
    simp only [R, eval_finsetSum, eval_mul, eval_C]
    have hterm : ∀ r : Fin N,
        F j r * lagrangeWeight w r * (nodal w r).eval (w q) = if q = r then F j r else 0 := by
      intro r
      rw [mul_assoc, lagrangeWeight_mul_nodal_eval hw r q]
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  have hR_deg_N : ∀ j : Fin (e2 + 1), (R j).natDegree ≤ N - 1 := by
    intro j
    refine natDegree_sum_le_of_forall_le _ _ fun q _ => ?_
    exact (natDegree_C_mul_le _ _).trans (by rw [nodal_natDegree])
  have hR_deg : ∀ j : Fin (e2 + 1), (R j).natDegree ≤ e2 + 1 := by
    intro j
    -- Downward induction on `k` showing `∀ d, e2 + 2 ≤ d → (R j).coeff d = 0`!
    -- Wait: prove `(R j).natDegree ≤ N - 1 - k` for all `k ≤ e1 + 1` by induction on `k`!
    have hind : ∀ k : ℕ, k ≤ e1 + 1 → (R j).natDegree ≤ N - 1 - k := by
      intro k
      induction k with
      | zero => intro _; simpa using hR_deg_N j
      | succ k ih =>
        intro hk
        have hprev : (R j).natDegree ≤ N - 1 - k := ih (by omega)
        -- Multiply `R j` by `X^k`: `k ≤ e1` and `deg (X^k * R j) ≤ N - 1`!
        let P : K[X] := X ^ k * R j
        have hPdeg : P.natDegree ≤ N - 1 := by
          refine natDegree_mul_le.trans ?_
          have hXk : (X ^ k : K[X]).natDegree ≤ k := natDegree_X_pow_le k
          omega
        have hcoeff : (R j).coeff (N - 1 - k) = 0 := by
          have hc1 : P.coeff (N - 1) = (R j).coeff (N - 1 - k) := by
            dsimp [P]
            rw [coeff_X_pow_mul']
            split_ifs with hle
            · rfl
            · omega
          rw [← hc1, coeff_top_eq_sum_lagrange hw hN1 hPdeg]
          have hsum_eq : (∑ q : Fin N, lagrangeWeight w q * P.eval (w q)) =
              ∑ q : Fin N, lagrangeWeight w q * (w q) ^ k * F j q := by
            refine Finset.sum_congr rfl fun q _ => ?_
            simp only [P, eval_mul, eval_pow, eval_X, hR_eval]
            ring
          rw [hsum_eq]
          exact hF_orth ⟨k, by omega⟩ j
        -- Since `(R j).natDegree ≤ N - 1 - k` and its `(N - 1 - k)`-th coeff is 0, `natDegree ≤ N - 1 - (k + 1)`!
        by_cases hzero : R j = 0
        · simp [hzero]
        · have hne : (R j).natDegree ≠ N - 1 - k := by
            intro heq
            have hlc := leadingCoeff_ne_zero.mpr hzero
            rw [leadingCoeff, heq] at hlc
            exact hlc hcoeff
          omega
    have hfin := hind (e1 + 1) (le_refl _)
    omega
  -- Helper: evaluate any polynomial `P` of `natDegree ≤ e2` as a finite sum over `Fin (e2 + 1)`.
  have hP_eval_fin : ∀ (P : K[X]), P.natDegree ≤ e2 → ∀ x : K,
      P.eval x = ∑ j : Fin (e2 + 1), P.coeff (j : ℕ) * x ^ (j : ℕ) := by
    intro P hPdeg x
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg), ← Fin.sum_univ_eq_sum_range]
  -- Step 2: Sum reversal for any `P ∈ K[X]` of degree `≤ e2`.
  have hRP_left : ∀ (P : K[X]), P.natDegree ≤ e2 → ∀ q : Fin N,
      (∑ j : Fin (e2 + 1), C (P.coeff (j : ℕ)) * R j).eval (w q) =
        ∑ p : Fin N, if p < q then
          lagrangeWeight w p * P.eval (w p) * (w p - w q) * evalBiv f (w p) (w q)
        else 0 := by
    intro P hPdeg q
    simp only [eval_finsetSum, eval_mul, eval_C, hR_eval]
    dsimp only [F]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpq : p < q
    · simp only [if_pos hpq]
      rw [hP_eval_fin P hPdeg (w p)]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    · simp [hpq]
  have hRP_right : ∀ (P : K[X]), P.natDegree ≤ e2 → ∀ q : Fin N,
      (∑ j : Fin (e2 + 1), C (P.coeff (j : ℕ)) * R j).eval (w q) =
        -(∑ p : Fin N, if q < p then
          lagrangeWeight w p * P.eval (w p) * (w p - w q) * evalBiv f (w p) (w q)
        else 0) := by
    intro P hPdeg q
    rw [hRP_left P hPdeg q]
    -- Apply Lagrange vanishing to `Q := P * (X - C (w q)) * sliceX f (w q)` (`natDegree ≤ N - 2`).
    let Q : K[X] := P * (X - C (w q)) * sliceX f (w q)
    have hQdeg : Q.natDegree ≤ N - 2 := by
      refine natDegree_mul_le.trans ?_
      have h1 : (P * (X - C (w q))).natDegree ≤ e2 + 1 := by
        refine natDegree_mul_le.trans ?_
        have hX : (X - C (w q)).natDegree ≤ 1 := by simp
        omega
      have h2 := sliceX_natDegree_le f (w q)
      omega
    have hsum0 := sum_lagrange_eq_zero hw hN2 hQdeg
    have hsplit : (∑ p : Fin N, lagrangeWeight w p * Q.eval (w p)) =
        (∑ p : Fin N, if p < q then lagrangeWeight w p * P.eval (w p) * (w p - w q) * evalBiv f (w p) (w q) else 0) +
        (∑ p : Fin N, if q < p then lagrangeWeight w p * P.eval (w p) * (w p - w q) * evalBiv f (w p) (w q) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hQeval : Q.eval (w p) = P.eval (w p) * (w p - w q) * evalBiv f (w p) (w q) := by
        simp only [Q, eval_mul, eval_sub, eval_X, eval_C, sliceX_eval]
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · have hnot : ¬(q < p) := not_lt_of_gt hpq
        simp only [if_pos hpq, if_neg hnot, add_zero, hQeval]; ring
      · simp [hQeval]
      · have hnot : ¬(p < q) := not_lt_of_gt hqp
        simp only [if_neg hnot, if_pos hqp, zero_add, hQeval]; ring
    rw [hsplit] at hsum0
    exact eq_neg_of_add_eq_zero_left hsum0
  -- Step 3: Show `R j = 0` for all `j : Fin (e2 + 1)`.
  have hR_zero : ∀ j : Fin (e2 + 1), R j = 0 := by
    refine vanish_of_basis_Pab hsum hw ?_
    intro a ha
    let Pab : K[X] :=
      (∏ r ∈ Finset.univ.filter (fun r : Fin N => (r : ℕ) < a), (X - C (w r))) *
      (∏ s ∈ Finset.univ.filter (fun s : Fin N => N - (e2 - a) ≤ (s : ℕ)), (X - C (w s)))
    have hPab_deg : Pab.natDegree ≤ e2 := by
      refine natDegree_mul_le.trans ?_
      have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin N => (r : ℕ) < a),
          (X - C (w r))).natDegree = a := by
        rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
        simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
        rw [show (Finset.univ.filter (fun r : Fin N => (r : ℕ) < a)) =
            Finset.image (fun x : Fin a => (⟨x.1, by omega⟩ : Fin N)) Finset.univ by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hr => ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩]
        rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))]
        simp
      have h2 : (∏ s ∈ Finset.univ.filter (fun s : Fin N => N - (e2 - a) ≤ (s : ℕ)),
          (X - C (w s))).natDegree = e2 - a := by
        rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
        simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
        rw [show (Finset.univ.filter (fun s : Fin N => N - (e2 - a) ≤ (s : ℕ))) =
            Finset.image (fun x : Fin (e2 - a) => (⟨N - (e2 - a) + x.1, by omega⟩ : Fin N)) Finset.univ by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hs => ⟨⟨s.1 - (N - (e2 - a)), by omega⟩, Fin.ext (by dsimp; omega)⟩,
                 fun ⟨x, hx⟩ => by rw [← hx]; dsimp; omega⟩]
        rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by
          have h' := congrArg Fin.val h; dsimp at h'; omega))]
        simp
      rw [h1, h2]; omega
    let RP : K[X] := ∑ j : Fin (e2 + 1), C (Pab.coeff (j : ℕ)) * R j
    have hRP_deg : RP.natDegree ≤ e2 + 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (natDegree_C_mul_le _ _).trans (hR_deg j)
    -- Root set: `{q : q ≤ a} ∪ {q : N - (e2 - a) - 1 ≤ q}` (size `e2 + 2`).
    let idxSet : Finset (Fin N) :=
      Finset.univ.filter (fun q : Fin N => (q : ℕ) ≤ a ∨ N - (e2 - a) - 1 ≤ (q : ℕ))
    have hidx_card : idxSet.card = e2 + 2 := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun q : Fin N => (q : ℕ) ≤ a))
          (Finset.univ.filter (fun q : Fin N => N - (e2 - a) - 1 ≤ (q : ℕ))) := by
        rw [Finset.disjoint_filter]
        intro q _ h1 h2; omega
      have hunion : idxSet =
          (Finset.univ.filter (fun q : Fin N => (q : ℕ) ≤ a)) ∪
          (Finset.univ.filter (fun q : Fin N => N - (e2 - a) - 1 ≤ (q : ℕ))) := by
        ext q; simp [idxSet]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hc1 : (Finset.univ.filter (fun q : Fin N => (q : ℕ) ≤ a)).card = a + 1 := by
        rw [show (Finset.univ.filter (fun q : Fin N => (q : ℕ) ≤ a)) =
            Finset.image (fun x : Fin (a + 1) => (⟨x.1, by omega⟩ : Fin N)) Finset.univ by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hq => ⟨⟨q.1, by omega⟩, rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; dsimp; omega⟩]
        rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))]
        simp
      have hc2 : (Finset.univ.filter (fun q : Fin N => N - (e2 - a) - 1 ≤ (q : ℕ))).card =
          e2 - a + 1 := by
        rw [show (Finset.univ.filter (fun q : Fin N => N - (e2 - a) - 1 ≤ (q : ℕ))) =
            Finset.image (fun x : Fin (e2 - a + 1) =>
              (⟨N - (e2 - a) - 1 + x.1, by omega⟩ : Fin N)) Finset.univ by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hq => ⟨⟨q.1 - (N - (e2 - a) - 1), by omega⟩, Fin.ext (by dsimp; omega)⟩,
                 fun ⟨x, hx⟩ => by rw [← hx]; dsimp; omega⟩]
        rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by
          have h' := congrArg Fin.val h; dsimp at h'; omega))]
        simp
      rw [hc1, hc2]; omega
    refine poly_eq_zero_of_roots (S := Finset.image w idxSet) ?_ ?_
    · change RP.natDegree < (Finset.image w idxSet).card
      rw [Finset.card_image_of_injective _ hw, hidx_card]; omega
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      rcases (Finset.mem_filter.mp hq).2 with hqa | hqb
      · rw [hRP_left Pab hPab_deg q]
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hpq
        · have hpa : (p : ℕ) < a := by
            have : (p : ℕ) < (q : ℕ) := hpq
            omega
          have hPzero : Pab.eval (w p) = 0 := by
            simp only [Pab, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
            exact mul_eq_zero_of_left
              (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpa⟩) (sub_self _)) _
          rw [hPzero]; ring
        · rfl
      · rw [hRP_right Pab hPab_deg q, neg_eq_zero]
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hqp
        · have hpb : N - (e2 - a) ≤ (p : ℕ) := by
            have : (q : ℕ) < (p : ℕ) := hqp
            omega
          have hPzero : Pab.eval (w p) = 0 := by
            simp only [Pab, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
            exact mul_eq_zero_of_right _
              (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpb⟩) (sub_self _))
          rw [hPzero]; ring
        · rfl
  have hF_zero : ∀ (j : Fin (e2 + 1)) (q : Fin N), F j q = 0 := by
    intro j q
    rw [← hR_eval j q, hR_zero j, eval_zero]
  -- Step 4: Vandermonde sweep — prove `sliceY f (w ⟨m, _⟩) = 0` by strong induction on `m ≤ e1`.
  have hslice_zero : ∀ m : ℕ, (hm : m ≤ e1) → sliceY f (w ⟨m, by omega⟩) = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let pm : Fin N := ⟨m, by omega⟩
      -- Show `evalBiv f (w pm) (w q) = 0` for all `q` with `m + 1 ≤ q.1 ≤ m + e2 + 1`.
      have hroot : ∀ q : Fin N, m + 1 ≤ (q : ℕ) → (q : ℕ) ≤ m + e2 + 1 →
          (sliceY f (w pm)).eval (w q) = 0 := by
        intro q hq1 hq2
        rw [sliceY_eval]
        -- Build `H(X) = ∏_{m+1 ≤ p < q} (X - w_p)`, of degree `q - m - 1 ≤ e2`.
        let S_mid : Finset (Fin N) :=
          Finset.univ.filter (fun p : Fin N => m + 1 ≤ (p : ℕ) ∧ (p : ℕ) < (q : ℕ))
        let H : K[X] := ∏ p ∈ S_mid, (X - C (w p))
        have hHdeg : H.natDegree ≤ e2 := by
          rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
          simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
          have hcard : S_mid.card ≤ q.1 - (m + 1) := by
            have hsub : S_mid ⊆ Finset.image
                (fun x : Fin (q.1 - (m + 1)) => (⟨m + 1 + x.1, by omega⟩ : Fin N)) Finset.univ := by
              intro p hp
              rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
              exact Finset.mem_image.mpr ⟨⟨p.1 - (m + 1), by omega⟩, Finset.mem_univ _,
                Fin.ext (by dsimp; omega)⟩
            exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
          omega
        -- Linear combination `∑_j H.coeff j * F j q = 0`.
        have hcomb : ∑ j : Fin (e2 + 1), H.coeff (j : ℕ) * F j q = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hF_zero j q, mul_zero]
        have hrew : (∑ j : Fin (e2 + 1), H.coeff (j : ℕ) * F j q) =
            ∑ p : Fin N, if p < q then
              lagrangeWeight w p * H.eval (w p) * (w p - w q) * evalBiv f (w p) (w q)
            else 0 := by
          dsimp only [F]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hpq : p < q
          · simp only [if_pos hpq]
            rw [hP_eval_fin H hHdeg (w p)]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          · simp [hpq]
        rw [hrew] at hcomb
        -- Every term with `p ≠ pm` vanishes (`p < m` by IH, `m < p < q` by `H`, `p ≥ q` by `if`).
        have hsingle : (∑ p : Fin N, if p < q then
            lagrangeWeight w p * H.eval (w p) * (w p - w q) * evalBiv f (w p) (w q) else 0) =
            lagrangeWeight w pm * H.eval (w pm) * (w pm - w q) * evalBiv f (w pm) (w q) := by
          rw [Finset.sum_eq_single pm]
          · have hpmq : pm < q := by change m < q.1; omega
            simp [hpmq]
          · intro p _ hppm
            split_ifs with hpq
            · by_cases hplt : (p : ℕ) < m
              · have hp_eq : p = ⟨p.1, by omega⟩ := rfl
                have hzero_slice := ih p.1 hplt (by omega)
                have hev : evalBiv f (w p) (w q) = 0 := by
                  rw [← sliceY_eval, hzero_slice, eval_zero]
                rw [hev]; ring
              · have hp_mem : p ∈ S_mid := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, hpq⟩
                  have hne : p.1 ≠ m := fun h => hppm (Fin.ext h)
                  omega
                have hHzero : H.eval (w p) = 0 := by
                  simp only [H, eval_prod, eval_sub, eval_X, eval_C]
                  exact Finset.prod_eq_zero hp_mem (sub_self _)
                rw [hHzero]; ring
            · rfl
          · intro h; exact absurd (Finset.mem_univ pm) h
        rw [hsingle] at hcomb
        have hlam_ne : lagrangeWeight w pm ≠ 0 := lagrangeWeight_ne_zero hw pm
        have hH_ne : H.eval (w pm) ≠ 0 := by
          simp only [H, eval_prod, eval_sub, eval_X, eval_C]
          refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
          have hp1 : m + 1 ≤ (p : ℕ) := (Finset.mem_filter.mp hp).2.1
          exact sub_ne_zero.mpr (fun h => by have := congrArg Fin.val (hw h); dsimp [pm] at this; omega)
        have hsub_ne : w pm - w q ≠ 0 :=
          sub_ne_zero.mpr (fun h => by have := congrArg Fin.val (hw h); dsimp [pm] at this; omega)
        have hprod_ne : lagrangeWeight w pm * H.eval (w pm) * (w pm - w q) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hlam_ne hH_ne) hsub_ne
        exact (mul_eq_zero.mp hcomb).resolve_left hprod_ne
      -- `sliceY f (w pm)` has `natDegree ≤ e2` and `e2 + 1` distinct roots `w(m+1)..w(m+e2+1)`.
      let rootSet : Finset K :=
        Finset.image (fun t : Fin (e2 + 1) => w ⟨m + 1 + t.1, by omega⟩) Finset.univ
      refine poly_eq_zero_of_roots (S := rootSet) ?_ ?_
      · change (sliceY f (w pm)).natDegree < rootSet.card
        rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by
          have := congrArg Fin.val (hw h); dsimp at this; omega))]
        simp only [Finset.card_univ, Fintype.card_fin]
        have hdeg := sliceY_natDegree_le f (w pm)
        omega
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        exact hroot ⟨m + 1 + t.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  -- Finally, for each `j`, `P_j(X) = ∑ i, f i j * X^i` has `natDegree ≤ e1` and vanishes on `w 0..w e1`.
  funext i j
  let Pj : K[X] := ∑ i' : Fin (e1 + 1), C (f i' j) * X ^ (i' : ℕ)
  have hPj_zero : Pj = 0 := by
    let rootSet : Finset K :=
      Finset.image (fun m : Fin (e1 + 1) => w ⟨m.1, by omega⟩) Finset.univ
    refine poly_eq_zero_of_roots (S := rootSet) ?_ ?_
    · rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by
        have := congrArg Fin.val (hw h); dsimp at this; omega))]
      simp only [Finset.card_univ, Fintype.card_fin]
      have hdeg : Pj.natDegree ≤ e1 :=
        natDegree_sum_le_of_forall_le _ _ fun i' _ =>
          (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.lt_succ_iff.mp i'.2))
      omega
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      have hsc := sliceY_coeff f (w ⟨m.1, by omega⟩) j
      rw [hslice_zero m.1 (Nat.lt_succ_iff.mp m.2), coeff_zero] at hsc
      simp only [Pj, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact hsc.symm
  have hcoeff := congrArg (fun p : K[X] => p.coeff (i : ℕ)) hPj_zero
  simp only [Pj, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro i' _ hi'
    have hne : (i : ℕ) ≠ (i' : ℕ) := fun h => hi' (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

end TransitiveDetector

end Harborth.Paper1
