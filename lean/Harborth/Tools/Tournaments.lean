import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Harborth.Tools.Detectors

/-!
# Algebraic tools: Tournaments
Paper: Section `sec:tools`.
Parts: Tournament, GenericField. Last result: `charP_genField_zmod2`.
-/

/-! ### Tournament -/
section
open scoped BigOperators
open Matrix

namespace Harborth.Tournaments

/-- A tournament on vertex type `V`, encoded via its `𝔽₂`-valued adjacency matrix `adj`. -/
structure Tournament (V : Type*) where
  adj : V → V → ZMod 2
  irrefl : ∀ v, adj v v = 0
  complete : ∀ u v, u ≠ v → adj u v + adj v u = 1

end Harborth.Tournaments
end

/-! ### GenericField -/
section
open scoped BigOperators Matrix
open Polynomial

namespace Harborth.Tournaments

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section GenericFields

/-- The generic rational function field `Frac(R[w₀, ..., w_{N-1}])`. -/
abbrev GenField (N : ℕ) (R : Type*) [CommRing R] [IsDomain R] : Type _ :=
  FractionRing (MvPolynomial (Fin N) R)

/-- The canonical generic nodes `w_i = X_i` in `GenField N R`. -/
noncomputable def genNodes (N : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    Fin N → GenField N R :=
  fun i => algebraMap (MvPolynomial (Fin N) R) (GenField N R) (MvPolynomial.X i)

lemma genNodes_injective (N : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    Function.Injective (genNodes N R) := by
  intro i j hij
  have hX : (MvPolynomial.X i : MvPolynomial (Fin N) R) = MvPolynomial.X j :=
    IsFractionRing.injective _ _ hij
  by_contra hne
  have hc := congrArg (MvPolynomial.eval (fun k : Fin N => if k = i then (1 : R) else 0)) hX
  simp only [MvPolynomial.eval_X, ↓reduceIte, if_neg (Ne.symm hne)] at hc
  exact one_ne_zero hc

/-- Vandermonde denominator polynomial `Δ_p = ∏_{r ≠ p} (X_p - X_r)` in `MvPolynomial (Fin N) R`. -/
noncomputable def deltaPoly (N : ℕ) (R : Type*) [CommRing R] (p : Fin N) :
    MvPolynomial (Fin N) R :=
  ∏ r ∈ Finset.univ.erase p, (MvPolynomial.X p - MvPolynomial.X r)

/-- Full product `Δ_all = ∏_p Δ_p` in `MvPolynomial (Fin N) R`. -/
noncomputable def deltaAllPoly (N : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin N) R :=
  ∏ p : Fin N, deltaPoly N R p

/-- Complementary factor `Δ_p' = ∏_{q ≠ p} Δ_q` so that `Δ_all = Δ_p * Δ_p'`. -/
noncomputable def deltaComplPoly (N : ℕ) (R : Type*) [CommRing R] (p : Fin N) :
    MvPolynomial (Fin N) R :=
  ∏ q ∈ Finset.univ.erase p, deltaPoly N R q

lemma map_deltaComplPoly {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : Fin N) :
    MvPolynomial.map f (deltaComplPoly N R p) = deltaComplPoly N S p := by
  simp [deltaComplPoly, deltaPoly, map_prod, map_sub]

lemma deltaPoly_mul_compl (N : ℕ) (R : Type*) [CommRing R] (p : Fin N) :
    deltaPoly N R p * deltaComplPoly N R p = deltaAllPoly N R := by
  unfold deltaComplPoly deltaAllPoly
  exact Finset.mul_prod_erase Finset.univ (deltaPoly N R) (Finset.mem_univ p)

/-- Evaluation of `Δ_p` at `w : Fin N → K` equals `∏_{r ≠ p} (w p - w r)`. -/
lemma eval₂_deltaPoly {N : ℕ} {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (w : Fin N → K) (p : Fin N) :
    MvPolynomial.eval₂ f w (deltaPoly N R p) = ∏ r ∈ Finset.univ.erase p, (w p - w r) := by
  simp [deltaPoly]

end GenericFields

section BilinearForms

/-- Characteristic-2 arithmetic helpers. -/
lemma char2_add_self {K : Type*} [Ring K] [CharP K 2] (x : K) : x + x = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc x + x = (2 : K) * x := (two_mul x).symm
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

lemma char2_neg_eq {K : Type*} [Ring K] [CharP K 2] (x : K) : -x = x :=
  (eq_neg_of_add_eq_zero_left (char2_add_self x)).symm

lemma char2_sub_eq_add {K : Type*} [Ring K] [CharP K 2] (x y : K) : x - y = x + y := by
  rw [sub_eq_add_neg, char2_neg_eq]

lemma char2_add_sq {K : Type*} [CommRing K] [CharP K 2] (x y : K) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc (x + y) ^ 2 = x ^ 2 + (2 : K) * x * y + y ^ 2 := by ring
    _ = x ^ 2 + 0 * x * y + y ^ 2 := by rw [h2]
    _ = x ^ 2 + y ^ 2 := by ring

/-- Exact Lagrange moment identity: for any injective `w : Fin N → K` (`N ≥ 1`) and any `d < N - 1`,
`∑ p : Fin N, lagrangeWeight w p * (w p) ^ d = 0`! -/
lemma lagrange_sum_pow_zero {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {w : Fin N → K} (hw : Function.Injective w) {d : ℕ} (hd : d < N - 1) :
    (∑ p : Fin N, Harborth.Detectors.lagrangeWeight w p * (w p) ^ d) = 0 := by
  have hinterp := Harborth.Detectors.lagrange_interp_eq hw hN (P := (Polynomial.X : K[X]) ^ d)
    (by rw [Polynomial.natDegree_X_pow]; omega)
  have hcoeff := congrArg (fun P : K[X] => P.coeff (N - 1)) hinterp
  rw [Polynomial.coeff_X_pow, if_neg (by omega : N - 1 ≠ d)] at hcoeff
  rw [Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ p : Fin N,
      (Polynomial.C ((Polynomial.X ^ d).eval (w p) * Harborth.Detectors.lagrangeWeight w p) *
        Harborth.Detectors.nodal w p).coeff (N - 1) =
      Harborth.Detectors.lagrangeWeight w p * (w p) ^ d := fun p => by
    rw [Polynomial.coeff_C_mul, Harborth.Detectors.nodal_coeff_top, mul_one, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm]
  simp_rw [hterm] at hcoeff
  exact hcoeff.symm

/-- Lift a `ZMod 2` tournament adjacency entry into ANY ring `K` (`0 ↦ 0`, `1 ↦ 1`). -/
def tourEntry {K : Type*} [Ring K] (z : ZMod 2) : K :=
  if z = 1 then 1 else 0

@[simp] lemma tourEntry_zero {K : Type*} [Ring K] : tourEntry (K := K) 0 = 0 := by
  simp [tourEntry]

lemma tourEntry_add_complete {K : Type*} [Ring K] {N : ℕ} (L : Tournament (Fin N))
    {p q : Fin N} (hpq : p ≠ q) :
    tourEntry (K := K) (L.adj p q) + tourEntry (K := K) (L.adj q p) = 1 := by
  have hc := L.complete p q hpq
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz2 (L.adj p q) with ha | ha <;> rcases hz2 (L.adj q p) with hb | hb
  · rw [ha, hb] at hc; exfalso; revert hc; decide
  · simp [ha, hb, tourEntry]
  · simp [ha, hb, tourEntry]
  · rw [ha, hb] at hc; exfalso; revert hc; decide

lemma tourEntry_map {R K : Type*} [Ring R] [Ring K] (f : R →+* K) (z : ZMod 2) :
    f (tourEntry (K := R) z) = tourEntry (K := K) z := by
  unfold tourEntry; split_ifs <;> simp

/-- Bivariate evaluation of a coefficient vector `c : Fin (e₁ + 1) × Fin (e₂ + 1) → K` at `(x, y)`. -/
def evalBivar {K : Type*} [CommRing K] {e₁ e₂ : ℕ}
    (c : Fin (e₁ + 1) × Fin (e₂ + 1) → K) (x y : K) : K :=
  ∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1), c ab * x ^ ab.1.1 * y ^ ab.2.1

/-- The Conjecture D bilinear form `B_{N, L}` on `P_{e₁, e₂}` over ANY field `K` (`w : Fin N → K`):
`B(f, g) = ∑_{p, q} L_{pq} λ_p λ_q (w_p - w_q) f(w_p, w_q) g(w_q, w_p)`.
(In characteristic 2, `w_p - w_q = w_p + w_q`.) -/
noncomputable def biformMat {K : Type*} [Field K] {N : ℕ} (L : Tournament (Fin N))
    (w : Fin N → K) (e₁ e₂ : ℕ) :
    Matrix (Fin (e₁ + 1) × Fin (e₂ + 1)) (Fin (e₁ + 1) × Fin (e₂ + 1)) K :=
  Matrix.of fun ab cd =>
    ∑ p : Fin N, ∑ q : Fin N,
      tourEntry (K := K) (L.adj p q) *
        Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
        (w p - w q) * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1)

/-- Helper: `RingHom.map_det` stated directly for `Matrix.map`. -/
lemma map_det_eq {α R S : Type*} [Fintype α] [DecidableEq α] [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix α α R) : (M.map φ).det = φ M.det :=
  (RingHom.map_det φ M).symm

/-- Generic double-sum bilinear pairing identity for bivariate polynomials. -/
lemma bivar_pairing_sum {K : Type*} [CommRing K] {N e₁ e₂ : ℕ}
    (c : Fin N → Fin N → K) (w : Fin N → K) (f g : Fin (e₁ + 1) × Fin (e₂ + 1) → K) :
    (∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1), f ab *
      (∑ cd : Fin (e₁ + 1) × Fin (e₂ + 1),
        (∑ p : Fin N, ∑ q : Fin N, c p q * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1)) * g cd)) =
    ∑ p : Fin N, ∑ q : Fin N, c p q * evalBivar f (w p) (w q) * evalBivar g (w q) (w p) := by
  symm
  calc
    (∑ p : Fin N, ∑ q : Fin N, c p q * evalBivar f (w p) (w q) * evalBivar g (w q) (w p))
      = ∑ p : Fin N, ∑ q : Fin N, ∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1), ∑ cd : Fin (e₁ + 1) × Fin (e₂ + 1),
          f ab * (c p q * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1) * g cd) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        unfold evalBivar
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun cd _ => ?_
        rw [pow_add, pow_add]; ring
    _ = ∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1), ∑ cd : Fin (e₁ + 1) × Fin (e₂ + 1),
          ∑ p : Fin N, ∑ q : Fin N,
          f ab * (c p q * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1) * g cd) := by
        -- Swap `(p, q)` past `(ab, cd)`:
        calc
          (∑ p, ∑ q, ∑ ab, ∑ cd, f ab * (c p q * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1) * g cd))
            = ∑ p, ∑ ab, ∑ cd, ∑ q, f ab * (c p q * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1) * g cd) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ab _ => Finset.sum_comm
          _ = ∑ ab, ∑ cd, ∑ p, ∑ q, f ab * (c p q * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1) * g cd) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ab _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun cd _ => ?_
        conv_rhs => arg 2; rw [Finset.sum_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        conv_rhs => arg 2; rw [Finset.sum_mul]
        rw [Finset.mul_sum]

/-- Bilinear pairing identity: `fᵀ * biformMat * g = ∑_{p, q} L_{pq} λ_p λ_q (w_p - w_q) f(w_p, w_q) g(w_q, w_p)`. -/
lemma biformMat_quad {K : Type*} [Field K] {N : ℕ} (L : Tournament (Fin N))
    (w : Fin N → K) (e₁ e₂ : ℕ) (f g : Fin (e₁ + 1) × Fin (e₂ + 1) → K) :
    dotProduct f ((biformMat L w e₁ e₂).mulVec g) =
      ∑ p : Fin N, ∑ q : Fin N,
        tourEntry (K := K) (L.adj p q) *
          Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
          (w p - w q) * evalBivar f (w p) (w q) * evalBivar g (w q) (w p) := by
  unfold dotProduct Matrix.mulVec biformMat
  simp only [Matrix.of_apply, dotProduct]
  exact bivar_pairing_sum (fun p q => tourEntry (K := K) (L.adj p q) *
    Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q * (w p - w q)) w f g

/-- **Functoriality of `biformMat` and `b3Mat`:** clearing denominators by `(Δ_all)^2` gives
an exact matrix over `MvPolynomial (Fin N) R` whose specialization at any injective `w : Fin N → K`
recovers `(eval Δ_all)^2 • biformMat L w e₁ e₂`! -/
noncomputable def biformPolyMat {N : ℕ} (R : Type*) [CommRing R] (L : Tournament (Fin N))
    (e₁ e₂ : ℕ) :
    Matrix (Fin (e₁ + 1) × Fin (e₂ + 1)) (Fin (e₁ + 1) × Fin (e₂ + 1)) (MvPolynomial (Fin N) R) :=
  Matrix.of fun ab cd =>
    ∑ p : Fin N, ∑ q : Fin N,
      MvPolynomial.C (tourEntry (K := R) (L.adj p q)) *
        deltaComplPoly N R p * deltaComplPoly N R q *
        (MvPolynomial.X p - MvPolynomial.X q) *
        MvPolynomial.X p ^ (ab.1.1 + cd.2.1) * MvPolynomial.X q ^ (ab.2.1 + cd.1.1)

lemma eval₂_deltaCompl_eq {N : ℕ} {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) {w : Fin N → K} (hw : Function.Injective w) (p : Fin N) :
    MvPolynomial.eval₂ f w (deltaComplPoly N R p) =
      MvPolynomial.eval₂ f w (deltaAllPoly N R) * Harborth.Detectors.lagrangeWeight w p := by
  have hmul := congrArg (MvPolynomial.eval₂ f w) (deltaPoly_mul_compl N R p)
  rw [MvPolynomial.eval₂_mul, eval₂_deltaPoly] at hmul
  have hne : (∏ r ∈ Finset.univ.erase p, (w p - w r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hr).1 (hw h.symm)))
  unfold Harborth.Detectors.lagrangeWeight
  rw [← hmul, mul_comm (∏ r ∈ Finset.univ.erase p, (w p - w r)), mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Canonical base ring hom `R →+* GenField N R` factoring through `MvPolynomial.C`,
avoiding any `RatAlgebra` diamond when `R = ℚ`. -/
noncomputable def genBaseHom (N : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    R →+* GenField N R :=
  (algebraMap (MvPolynomial (Fin N) R) (GenField N R)).comp MvPolynomial.C

lemma eval₂_genNodes_eq_algebraMap {N : ℕ} (R : Type*) [CommRing R] [IsDomain R] :
    MvPolynomial.eval₂ (genBaseHom N R) (genNodes N R) =
      algebraMap (MvPolynomial (Fin N) R) (GenField N R) := by
  funext P
  induction P using MvPolynomial.induction_on with
  | C r => simp [genBaseHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, genNodes]

lemma biformPolyMat_eval₂ {N : ℕ} {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (L : Tournament (Fin N)) {w : Fin N → K} (hw : Function.Injective w)
    (e₁ e₂ : ℕ) :
    (biformPolyMat R L e₁ e₂).map (MvPolynomial.eval₂ f w) =
      (MvPolynomial.eval₂ f w (deltaAllPoly N R) ^ 2) • biformMat L w e₁ e₂ := by
  ext ab cd
  have hte : ∀ b : ZMod 2, MvPolynomial.eval₂ f w (MvPolynomial.C (tourEntry (K := R) b)) = tourEntry (K := K) b :=
    fun b => by rw [MvPolynomial.eval₂_C, tourEntry_map]
  simp only [Matrix.map_apply, biformPolyMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    biformMat, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hte, eval₂_deltaCompl_eq f hw]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- **Monomial-Parity Lemma (Zero-Derivative Diagonal Divisibility in Char 2):**
If `P : Fin N → MvPolynomial (Fin N) (ZMod 2)` satisfies `∑ p, X_p * (P p)^2 = 0`, then `∀ p, P p = 0`! -/
theorem sum_X_mul_sq_eq_zero {N : ℕ} (P : Fin N → MvPolynomial (Fin N) (ZMod 2))
    (hsum : (∑ p : Fin N, MvPolynomial.X p * (P p) ^ 2) = 0) :
    ∀ p : Fin N, P p = 0 := by
  -- In `MvPolynomial (Fin N) (ZMod 2)`, `(f^2).coeff m ≠ 0 → ∀ i, Even (m i)`!
  have heven_sq : ∀ (f : MvPolynomial (Fin N) (ZMod 2)) (m : Fin N →₀ ℕ),
      MvPolynomial.coeff m (f ^ 2) ≠ 0 → ∀ i : Fin N, Even (m i) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      intro m hm i
      rw [← map_pow, MvPolynomial.coeff_C] at hm
      split_ifs at hm with h0
      · subst h0; simp
      · exact absurd rfl hm
    | add f g ihf ihg =>
      intro m hm i
      rw [char2_add_sq, MvPolynomial.coeff_add] at hm
      by_cases hf : MvPolynomial.coeff m (f ^ 2) ≠ 0
      · exact ihf m hf i
      · push Not at hf; rw [hf, zero_add] at hm; exact ihg m hm i
    | mul_X f j ih =>
      intro m hm i
      have hsq : (f * MvPolynomial.X j) ^ 2 = f ^ 2 * MvPolynomial.X j ^ 2 := by ring
      rw [hsq, sq (MvPolynomial.X j), ← mul_assoc, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X'] at hm
      split_ifs at hm with h1 h2
      · have hprev := ih (m - Finsupp.single j 1 - Finsupp.single j 1) hm i
        by_cases hij : i = j
        · subst hij
          have hm1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h1)
          have hm2 : 1 ≤ (m - Finsupp.single i 1 : Fin N →₀ ℕ) i :=
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h2)
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hm2 hprev
          rcases hprev with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        · simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hij), tsub_zero] at hprev
          exact hprev
      · exact absurd rfl hm
      · exact absurd rfl hm
  intro p
  by_contra hp
  have hpsq : (P p) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have hex : ∃ m : Fin N →₀ ℕ, MvPolynomial.coeff m ((P p) ^ 2) ≠ 0 := by
    by_contra hall; push Not at hall; apply hpsq; ext m; exact hall m
  rcases hex with ⟨m, hm⟩
  have hmeven : ∀ i : Fin N, Even (m i) := heven_sq (P p) m hm
  have hc0 := congrArg (MvPolynomial.coeff (m + Finsupp.single p 1)) hsum
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc0
  have hterm : ∀ q : Fin N,
      MvPolynomial.coeff (m + Finsupp.single p 1) (MvPolynomial.X q * (P q) ^ 2) =
      if q = p then MvPolynomial.coeff m ((P p) ^ 2) else 0 := fun q => by
    rw [mul_comm, MvPolynomial.coeff_mul_X']
    by_cases hqp : q = p
    · subst hqp
      have hmem : q ∈ (m + Finsupp.single q 1).support :=
        Finsupp.mem_support_iff.mpr (by simp)
      rw [if_pos rfl, if_pos hmem, add_tsub_cancel_right]
    · rw [if_neg hqp]
      split_ifs with hmem
      · by_contra hne
        have hev := heven_sq (P q) (m + Finsupp.single p 1 - Finsupp.single q 1) hne p
        have hmp := hmeven p
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm hqp), tsub_zero] at hev
        rcases hmp with ⟨a, ha⟩; rcases hev with ⟨b, hb⟩; omega
      · rfl
  simp_rw [hterm] at hc0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc0
  exact hm hc0

theorem biform_diag_zero_of_ker {N e₁ e₂ : ℕ} (hN : e₁ + e₂ + 3 = N) (L : Tournament (Fin N))
    (f : Fin (e₁ + 1) × Fin (e₂ + 1) → GenField N (ZMod 2))
    (hf : (biformMat L (genNodes N (ZMod 2)) e₁ e₂).mulVec f = 0) :
    ∀ p : Fin N, evalBivar f (genNodes N (ZMod 2) p) (genNodes N (ZMod 2) p) = 0 := by
  let K := GenField N (ZMod 2)
  let w := genNodes N (ZMod 2)
  have hw : Function.Injective w := genNodes_injective N (ZMod 2)
  have hff : dotProduct f ((biformMat L w e₁ e₂).mulVec f) = 0 := by rw [hf, dotProduct_zero]
  rw [biformMat_quad] at hff
  -- Step 1a: Pair `(p, q)` with `(q, p)` in char 2 using `L_{pq} + L_{qp} = 1` for `p ≠ q`!
  have hdiag : (∑ p : Fin N, ∑ q : Fin N,
      tourEntry (K := K) (L.adj p q) *
        Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
        (w p - w q) * evalBivar f (w p) (w q) * evalBivar f (w q) (w p)) =
      ∑ p : Fin N, w p * (Harborth.Detectors.lagrangeWeight w p * evalBivar f (w p) (w p)) ^ 2 := by
    have h1 : (∑ p : Fin N, ∑ q : Fin N,
        tourEntry (K := K) (L.adj p q) *
          Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
          (w p - w q) * evalBivar f (w p) (w q) * evalBivar f (w q) (w p)) =
        ∑ p : Fin N, ∑ q : Fin N,
          if p = q then (0 : K)
          else Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
            w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) := by
      have hsplit : ∀ p q : Fin N,
          tourEntry (K := K) (L.adj p q) * Harborth.Detectors.lagrangeWeight w p *
            Harborth.Detectors.lagrangeWeight w q * (w p - w q) * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) =
          tourEntry (K := K) (L.adj p q) * Harborth.Detectors.lagrangeWeight w p *
            Harborth.Detectors.lagrangeWeight w q * w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) +
          tourEntry (K := K) (L.adj p q) * Harborth.Detectors.lagrangeWeight w p *
            Harborth.Detectors.lagrangeWeight w q * w q * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) := by
        intro p q; rw [char2_sub_eq_add]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      by_cases hpq : p = q
      · subst hpq
        simp only [L.irrefl, tourEntry_zero, zero_mul, add_zero, ↓reduceIte]
      · rw [if_neg hpq]
        have hcomp := tourEntry_add_complete (K := K) L hpq
        calc tourEntry (L.adj p q) * Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
              w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) +
            tourEntry (L.adj q p) * Harborth.Detectors.lagrangeWeight w q * Harborth.Detectors.lagrangeWeight w p *
              w p * evalBivar f (w q) (w p) * evalBivar f (w p) (w q)
            = (tourEntry (L.adj p q) + tourEntry (L.adj q p)) * Harborth.Detectors.lagrangeWeight w p *
                Harborth.Detectors.lagrangeWeight w q * w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) := by ring
          _ = _ := by rw [hcomp, one_mul]
    rw [h1]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    -- Full sum over `q` vanishes by Lagrange since `deg_q(f(w_p, Y) * f(Y, w_p)) ≤ e₂ + e₁ = N - 3 < N - 1`!
    have hfull : (∑ q : Fin N,
        Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
        w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p)) = 0 := by
      calc
        (∑ q : Fin N,
            Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
            w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p))
          = ∑ q : Fin N, ∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1), ∑ cd : Fin (e₁ + 1) × Fin (e₂ + 1),
              (Harborth.Detectors.lagrangeWeight w p * w p * f ab * f cd * w p ^ (ab.1.1 + cd.2.1)) *
                (Harborth.Detectors.lagrangeWeight w q * w q ^ (ab.2.1 + cd.1.1)) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            unfold evalBivar
            conv_lhs => arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ab _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun cd _ => ?_
            rw [pow_add, pow_add]; ring
        _ = ∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1), ∑ cd : Fin (e₁ + 1) × Fin (e₂ + 1),
              (Harborth.Detectors.lagrangeWeight w p * w p * f ab * f cd * w p ^ (ab.1.1 + cd.2.1)) *
              (∑ q : Fin N, Harborth.Detectors.lagrangeWeight w q * w q ^ (ab.2.1 + cd.1.1)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ab _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun cd _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by
            refine Finset.sum_eq_zero (fun ab _ => Finset.sum_eq_zero (fun cd _ => ?_))
            rw [lagrange_sum_pow_zero (by omega) hw (by omega), mul_zero]
    have hsplit_p : (∑ q : Fin N,
        if p = q then (0 : K)
        else Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
          w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p)) +
        w p * (Harborth.Detectors.lagrangeWeight w p * evalBivar f (w p) (w p)) ^ 2 =
      ∑ q : Fin N,
        Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
        w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      simp only [↓reduceIte, zero_add]
      have her : (∑ q ∈ Finset.univ.erase p,
          if p = q then (0 : K)
          else Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
            w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p)) =
          ∑ q ∈ Finset.univ.erase p,
            Harborth.Detectors.lagrangeWeight w p * Harborth.Detectors.lagrangeWeight w q *
            w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) :=
        Finset.sum_congr rfl (fun q hq => if_neg (Ne.symm (Finset.mem_erase.mp hq).1))
      rw [her]; ring
    rw [hfull] at hsplit_p
    have hneg := eq_neg_of_add_eq_zero_left hsplit_p
    rw [char2_neg_eq] at hneg
    exact hneg
  rw [hdiag] at hff
  -- Step 1b: Clear denominators of `λ_p * f(w_p, w_p)` into `MvPolynomial (Fin N) (ZMod 2)` and apply `sum_X_mul_sq_eq_zero`!
  let R := MvPolynomial (Fin N) (ZMod 2)
  have hclear : ∃ (D : R) (P : Fin N → R), D ≠ 0 ∧
      ∀ p : Fin N, algebraMap R K (P p) = algebraMap R K D * (Harborth.Detectors.lagrangeWeight w p * evalBivar f (w p) (w p)) := by
    -- Express each `λ_p * f(w_p, w_p) = num_p / den_p` with `den_p ≠ 0`, then take `D = ∏_q den_q`!
    have hex : ∀ p : Fin N, ∃ (num den : R), den ≠ 0 ∧
        Harborth.Detectors.lagrangeWeight w p * evalBivar f (w p) (w p) = algebraMap R K num / algebraMap R K den := by
      intro p
      rcases IsFractionRing.div_surjective (A := R) (Harborth.Detectors.lagrangeWeight w p * evalBivar f (w p) (w p)) with
        ⟨num, den, hden, heq⟩
      exact ⟨num, den, nonZeroDivisors.ne_zero hden, heq.symm⟩
    choose num den hden heq using hex
    refine ⟨∏ q : Fin N, den q, fun p => num p * ∏ q ∈ Finset.univ.erase p, den q,
      Finset.prod_ne_zero_iff.mpr (fun q _ => hden q), fun p => ?_⟩
    rw [heq p, map_mul, map_prod, map_prod]
    have hd_ne : algebraMap R K (den p) ≠ 0 := fun h => hden p (IsFractionRing.injective R K (h.trans (map_zero _).symm))
    rw [← Finset.mul_prod_erase Finset.univ (fun q => algebraMap R K (den q)) (Finset.mem_univ p)]
    rw [mul_comm (algebraMap R K (den p)), mul_assoc, mul_div_cancel₀ _ hd_ne, mul_comm]
  rcases hclear with ⟨D, P, hDne, hPeq⟩
  have hpoly0 : (∑ p : Fin N, MvPolynomial.X p * (P p) ^ 2) = 0 := by
    apply IsFractionRing.injective R K
    rw [map_zero, map_sum]
    have hterm : ∀ p : Fin N, algebraMap R K (MvPolynomial.X p * (P p) ^ 2) =
        (algebraMap R K D) ^ 2 * (w p * (Harborth.Detectors.lagrangeWeight w p * evalBivar f (w p) (w p)) ^ 2) := fun p => by
      rw [map_mul, map_pow, hPeq p]
      change w p * (algebraMap R K D * (Harborth.Detectors.lagrangeWeight w p * evalBivar f (w p) (w p))) ^ 2 = _
      ring
    simp_rw [hterm, ← Finset.mul_sum, hff, mul_zero]
  have hP0 := sum_X_mul_sq_eq_zero P hpoly0
  intro p
  have h0 := hPeq p
  rw [hP0 p, map_zero] at h0
  have hD_neK : algebraMap R K D ≠ 0 := fun h => hDne (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have hmul0 : Harborth.Detectors.lagrangeWeight w p * evalBivar f (w p) (w p) = 0 :=
    (mul_eq_zero.mp h0.symm).resolve_left hD_neK
  exact (mul_eq_zero.mp hmul0).resolve_left (Harborth.Detectors.lagrangeWeight_ne_zero hw p)

/-- **Algebraic Diagonal Factoring Lemma:**
If a bivariate polynomial `f` of bidegree `≤ (e₁, e₂)` (`e₁ + e₂ < N`) vanishes at `(w p, w p)`
for all `p : Fin N` (injective `w`), then:
  - if `e₂ = 0`, `f = 0`;
  - if `e₁ ≥ 1, e₂ ≥ 1`, there exists `h` of bidegree `≤ (e₁ - 1, e₂ - 1)` such that
    `∀ x y, evalBivar f x y = (x - y) * evalBivar h x y`! -/
lemma bivar_factor_diag {K : Type*} [Field K] {N e₁ e₂ : ℕ} (hdeg : e₁ + e₂ < N)
    {w : Fin N → K} (hw : Function.Injective w)
    (f : Fin (e₁ + 1) × Fin (e₂ + 1) → K)
    (hdiag : ∀ p : Fin N, evalBivar f (w p) (w p) = 0) :
    (e₂ = 0 → f = 0) ∧
    (1 ≤ e₁ → 1 ≤ e₂ →
      ∃ h : Fin e₁ × Fin e₂ → K,
        (∀ x y : K, evalBivar f x y = (x - y) *
          (∑ ab : Fin e₁ × Fin e₂, h ab * x ^ ab.1.1 * y ^ ab.2.1)) ∧
        (h = 0 → f = 0)) := by
  -- View `f(X, X)` as a univariate polynomial in `K[X]` of degree `≤ e₁ + e₂ < N`:
  let diagPoly : K[X] := ∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1), Polynomial.C (f ab) * Polynomial.X ^ (ab.1.1 + ab.2.1)
  have hdiag_deg : diagPoly.natDegree < N := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    change Finset.sup _ _ < N
    rw [Finset.sup_lt_iff (by omega : 0 < N)]
    intro ab _
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]; omega
  have hdiag_eval : ∀ p : Fin N, diagPoly.eval (w p) = 0 := fun p => by
    simp only [diagPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, pow_add]
    simpa [evalBivar, mul_assoc] using hdiag p
  have hdiag_zero : diagPoly = 0 := Harborth.Detectors.eq_zero_of_eval_eq_zero hw hdiag_deg hdiag_eval
  -- Therefore for EVERY `s : ℕ`, `∑_{a + b = s} f (a, b) = 0`!
  have hsum_anti : ∀ s : ℕ,
      (∑ ab ∈ (Finset.univ : Finset (Fin (e₁ + 1) × Fin (e₂ + 1))).filter (fun ab => ab.1.1 + ab.2.1 = s), f ab) = 0 := by
    intro s
    have hc := congrArg (fun P : K[X] => P.coeff s) hdiag_zero
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
    simp only [Polynomial.coeff_C_mul_X_pow] at hc
    rw [← Finset.sum_filter] at hc
    simpa [eq_comm] using hc
  constructor
  · intro he2
    subst he2
    funext ⟨a, b⟩
    have hb : b = 0 := Fin.ext (by omega)
    subst hb
    have h0 := hsum_anti a.1
    have hfil : (Finset.univ : Finset (Fin (e₁ + 1) × Fin 1)).filter (fun ab => ab.1.1 + ab.2.1 = a.1) = {(a, 0)} := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      have hy : y.1 = 0 := by omega
      constructor
      · intro h; exact ⟨by omega, hy⟩
      · rintro ⟨hx, _⟩; omega
    rw [hfil, Finset.sum_singleton] at h0
    exact h0
  · intro h1 h2
    -- Explicit anti-diagonal partial-sum quotient: `h (a, b) = ∑_{j = 0}^{b} f (a + 1 + j, b - j)`!
    --Wait: let's check `(x - y) * ∑_{a < e₁, b < e₂} h(a, b) x^a y^b`:
    --  coeff of `x^A y^B` is `h(A - 1, B) - h(A, B - 1)`!
    --  Define `h(a, b) := ∑_{r : Fin (e₂ + 1)} if r.1 ≤ b ∧ a + 1 + (b - r.1) ≤ e₁ then f (a + 1 + (b - r.1), r) else 0`
    --  Wait: even simpler! `h(a, b) := - ∑_{t : Fin (e₂ + 1)} if b < t.1 ∧ a + b + 1 - t.1 ≤ e₁ ...`?
    --  Let's check directly: `h(a, b) = ∑_{p ∈ univ} if p.1.1 + p.2.1 = a.1 + b.1 + 1 ∧ p.2.1 ≤ b.1 then f p else 0`!
    --  Check coeff of `x^A y^B` (`0 ≤ A ≤ e₁, 0 ≤ B ≤ e₂`):
    --   - `h(A - 1, B)` (if `A ≥ 1`, else 0): sums `f(p)` with `p.1 + p.2 = A + B` and `p.2 ≤ B`!
    --     Wait: if `A = 0`, any `p` with `p.1 + p.2 = B` and `p.2 ≤ B` has `p.1 ≥ 0`, wait: `p.2 = B` gives `p = (0, B)`!
    --     So we MUST check `h(A - 1, B)` when `A = 0` is `0`, which means for `A = 0`, `-h(0, B - 1)` must equal `f(0, B)`!
    --     Let's check `-h(0, B - 1)` when `B ≥ 1`: `h(0, B - 1)` sums `f(p)` with `p.1 + p.2 = B` and `p.2 ≤ B - 1`,
    --     which is ALL terms on diagonal `A + B = B` EXCEPT `p = (0, B)`!
    --     Since `∑_{p.1 + p.2 = B} f(p) = 0`, `-h(0, B - 1) = f(0, B)`!!
    --   - Check `B = 0`: `h(A - 1, 0)` sums `f(p)` with `p.1 + p.2 = A` and `p.2 ≤ 0`, i.e., ONLY `p = (A, 0)`! So `h(A - 1, 0) = f(A, 0)`!
    --   - Check `A = 0, B = 0`: `hsum_anti 0` gives `f(0, 0) = 0 = 0 - 0`!
    --   - Check `A ≥ 1, B ≥ 1`:
    --     * If `A ≤ e₁` and `B ≤ e₂ - 1`: `h(A - 1, B) - h(A, B - 1)` = `(sum p.2 ≤ B) - (sum p.2 ≤ B - 1)` = `f(A, B)`!
    --     * If `A = e₁, B = e₂`: `h(e₁ - 1, e₂)` is out of range! Wait: `p.1 + p.2 = e₁ + e₂` has ONLY ONE pair `(e₁, e₂)` so `hsum_anti (e₁ + e₂)` gives `f(e₁, e₂) = 0`!
    --     * If `A < e₁, B = e₂`: `h(A - 1, e₂)` is out of range (`e₂ ∉ Fin e₂`), while `h(A, e₂ - 1)` sums `p.2 ≤ e₂ - 1` on diagonal `A + e₂`, which is ALL pairs EXCEPT `(A, e₂)`, so `-h(A, e₂ - 1) = f(A, e₂)`!!
    -- OH!! THAT FORMULA WORKS FOR EVERY SINGLE `(A, B) ∈ Fin (e₁ + 1) × Fin (e₂ + 1)`!!
    let h : Fin e₁ × Fin e₂ → K := fun ab =>
      ∑ p ∈ (Finset.univ : Finset (Fin (e₁ + 1) × Fin (e₂ + 1))).filter
        (fun p => p.1.1 + p.2.1 = ab.1.1 + ab.2.1 + 1 ∧ p.2.1 ≤ ab.2.1), f p
    have hcoeff_eq : ∀ ab : Fin (e₁ + 1) × Fin (e₂ + 1),
        f ab = (if ha : 0 < ab.1.1 ∧ ab.2.1 < e₂ then h (⟨ab.1.1 - 1, by omega⟩, ⟨ab.2.1, ha.2⟩) else 0) -
               (if hb : ab.1.1 < e₁ ∧ 0 < ab.2.1 then h (⟨ab.1.1, hb.1⟩, ⟨ab.2.1 - 1, by omega⟩) else 0) := by
      intro ⟨a, b⟩
      let S := (Finset.univ : Finset (Fin (e₁ + 1) × Fin (e₂ + 1))).filter (fun p => p.1.1 + p.2.1 = a.1 + b.1)
      have hS0 : ∑ p ∈ S, f p = 0 := hsum_anti (a.1 + b.1)
      have hleft : (if ha : 0 < a.1 ∧ b.1 < e₂ then h (⟨a.1 - 1, by omega⟩, ⟨b.1, ha.2⟩) else 0) =
          if b.1 < e₂ then ∑ p ∈ S.filter (fun p => p.2.1 ≤ b.1), f p else 0 := by
        by_cases hb : b.1 < e₂
        · rw [if_pos hb]
          by_cases ha : 0 < a.1
          · rw [dif_pos ⟨ha, hb⟩]
            dsimp only [h]
            congr 1; ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> (intro hp; omega)
          · rw [dif_neg (by omega)]
            -- Here `a.1 = 0`, so `p.1 + p.2 = b.1` implies `p.2 ≤ b.1` automatically; sum over `S` is `0`!
            have heqS : S.filter (fun p => p.2.1 ≤ b.1) = S := by
              ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; constructor <;> (intro hp; omega)
            rw [heqS, hS0]
        · rw [if_neg hb, dif_neg (by omega)]
      have hright : (if hb : a.1 < e₁ ∧ 0 < b.1 then h (⟨a.1, hb.1⟩, ⟨b.1 - 1, by omega⟩) else 0) =
          ∑ p ∈ S.filter (fun p => p.2.1 < b.1), f p := by
        by_cases hb : 0 < b.1
        · by_cases ha : a.1 < e₁
          · rw [dif_pos ⟨ha, hb⟩]
            dsimp only [h]
            congr 1; ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> (intro hp; omega)
          · rw [dif_neg (by omega)]
            -- Here `a.1 = e₁`, so no `p ∈ S` can have `p.2 < b.1` (that would force `p.1 > e₁`)!
            have hemp : S.filter (fun p => p.2.1 < b.1) = ∅ := by
              ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              intro hp; have := p.1.2; omega
            rw [hemp, Finset.sum_empty]
        · rw [dif_neg (by omega)]
          have hemp : S.filter (fun p => p.2.1 < b.1) = ∅ := by
            ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty]
      rw [hleft, hright]
      by_cases hb : b.1 < e₂
      · rw [if_pos hb]
        have hsplit : S.filter (fun p => p.2.1 ≤ b.1) = insert (a, b) (S.filter (fun p => p.2.1 < b.1)) := by
          ext ⟨x, y⟩; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rintro ⟨hsum, hle⟩
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact Or.inr ⟨hsum, hlt⟩
            · exact Or.inl ⟨by omega, heq⟩
          · rintro (⟨hx, hy⟩ | ⟨hsum, hlt⟩)
            · exact ⟨by omega, by omega⟩
            · exact ⟨hsum, le_of_lt hlt⟩
        have hnot : (a, b) ∉ S.filter (fun p => p.2.1 < b.1) := by simp
        rw [hsplit, Finset.sum_insert hnot]; ring
      · rw [if_neg hb, zero_sub]
        -- Here `b.1 = e₂`, so `S = insert (a, b) (S.filter (p.2 < b))`!
        have hsplit : S = insert (a, b) (S.filter (fun p => p.2.1 < b.1)) := by
          ext ⟨x, y⟩; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq, Fin.ext_iff]
          have hy : y.1 ≤ e₂ := by omega
          constructor
          · intro hsum
            by_cases heq : y.1 = b.1
            · exact Or.inl ⟨by omega, heq⟩
            · exact Or.inr ⟨hsum, by omega⟩
          · rintro (⟨hx, hy'⟩ | ⟨hsum, _⟩)
            · omega
            · exact hsum
        have hnot : (a, b) ∉ S.filter (fun p => p.2.1 < b.1) := by simp
        rw [hsplit, Finset.sum_insert hnot] at hS0
        exact eq_neg_of_add_eq_zero_left hS0
    refine ⟨h, ?_, fun hh0 => by funext ab; rw [hcoeff_eq ab, hh0]; simp⟩
    intro x y
    unfold evalBivar
    have hsplit_eval : ∀ ab : Fin (e₁ + 1) × Fin (e₂ + 1),
        f ab * x ^ ab.1.1 * y ^ ab.2.1 =
          (if ha : 0 < ab.1.1 ∧ ab.2.1 < e₂ then h (⟨ab.1.1 - 1, by omega⟩, ⟨ab.2.1, ha.2⟩) else 0) * x ^ ab.1.1 * y ^ ab.2.1 -
          (if hb : ab.1.1 < e₁ ∧ 0 < ab.2.1 then h (⟨ab.1.1, hb.1⟩, ⟨ab.2.1 - 1, by omega⟩) else 0) * x ^ ab.1.1 * y ^ ab.2.1 := by
      intro ab; rw [hcoeff_eq ab]; ring
    simp_rw [hsplit_eval, Finset.sum_sub_distrib]
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · -- First sum: `x * ∑ h(a, b) x^a y^b` = `∑_{a ≥ 1, b < e₂} h(a-1, b) x^a y^b`!
      rw [← Finset.sum_filter_of_ne (p := fun ab : Fin (e₁ + 1) × Fin (e₂ + 1) => 0 < ab.1.1 ∧ ab.2.1 < e₂)
        (fun ab _ hne => by by_contra h; exact hne (by rw [dif_neg h]; simp))]
      refine Finset.sum_bij (fun ab hab => (⟨ab.1.1 - 1, by have := (Finset.mem_filter.mp hab).2; have := ab.1.2; omega⟩,
          ⟨ab.2.1, (Finset.mem_filter.mp hab).2.2⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ h1 a₂ h2 heq => by
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          have := congrArg (fun p : Fin e₁ × Fin e₂ => (p.1.1, p.2.1)) heq
          simp only [Prod.mk.injEq] at this
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext this.2))
        (fun ab _ => ⟨(⟨ab.1.1 + 1, by have := ab.1.2; omega⟩, ⟨ab.2.1, by have := ab.2.2; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _, ab.2.2⟩,
          Prod.ext (Fin.ext (by simp)) (Fin.ext rfl)⟩)
        (fun ab hab => by
          have h' := (Finset.mem_filter.mp hab).2
          rw [dif_pos h']
          have hpow : x ^ ab.1.1 = x * x ^ (ab.1.1 - 1) := by
            conv_lhs => rw [show ab.1.1 = (ab.1.1 - 1) + 1 by omega, pow_succ]
            ring
          rw [hpow]; ring)
    · -- Second sum: `y * ∑ h(a, b) x^a y^b` = `∑_{a < e₁, b ≥ 1} h(a, b-1) x^a y^b`!
      rw [← Finset.sum_filter_of_ne (p := fun ab : Fin (e₁ + 1) × Fin (e₂ + 1) => ab.1.1 < e₁ ∧ 0 < ab.2.1)
        (fun ab _ hne => by by_contra h; exact hne (by rw [dif_neg h]; simp))]
      refine Finset.sum_bij (fun ab hab => (⟨ab.1.1, (Finset.mem_filter.mp hab).2.1⟩,
          ⟨ab.2.1 - 1, by have := (Finset.mem_filter.mp hab).2; have := ab.2.2; omega⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ h1 a₂ h2 heq => by
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          have := congrArg (fun p : Fin e₁ × Fin e₂ => (p.1.1, p.2.1)) heq
          simp only [Prod.mk.injEq] at this
          exact Prod.ext (Fin.ext this.1) (Fin.ext (by omega)))
        (fun ab _ => ⟨(⟨ab.1.1, by have := ab.1.2; omega⟩, ⟨ab.2.1 + 1, by have := ab.2.2; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ab.1.2, Nat.succ_pos _⟩,
          Prod.ext (Fin.ext rfl) (Fin.ext (by simp))⟩)
        (fun ab hab => by
          have h' := (Finset.mem_filter.mp hab).2
          rw [dif_pos h']
          have hpow : y ^ ab.2.1 = y * y ^ (ab.2.1 - 1) := by
            conv_lhs => rw [show ab.2.1 = (ab.2.1 - 1) + 1 by omega, pow_succ]
            ring
          rw [hpow]; ring)

end BilinearForms

section Theorem15

open scoped Matrix

/-- General Lagrange weight on any finite vertex set `V`. -/
noncomputable def lagWt {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (w : V → K) (p : V) : K :=
  (∏ r ∈ Finset.univ.erase p, (w p - w r))⁻¹

lemma lagWt_eq_lagrangeWeight {N : ℕ} {K : Type*} [Field K] (w : Fin N → K) (p : Fin N) :
    lagWt w p = Harborth.Detectors.lagrangeWeight w p := rfl

lemma lagWt_reindex {V W K : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Field K] (e : V ≃ W) (w : W → K) (p : V) :
    lagWt (w ∘ e) p = lagWt w (e p) := by
  unfold lagWt
  congr 1
  refine Finset.prod_bij (fun r _ => e r)
    (fun r hr => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hr).1 (e.injective h), Finset.mem_univ _⟩)
    (fun r₁ _ r₂ _ h => e.injective h)
    (fun s hs => ⟨e.symm s, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hs).1 (by rw [← h, e.apply_symm_apply]), Finset.mem_univ _⟩, e.apply_symm_apply s⟩)
    (fun _ _ => rfl)

lemma lagWt_sum_pow_zero {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    {w : V → K} (hw : Function.Injective w) {k : ℕ} (hk : k + 1 < Fintype.card V) :
    (∑ p : V, lagWt w p * w p ^ k) = 0 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hwe : Function.Injective (w ∘ e) := hw.comp e.injective
  have hsum : (∑ p : V, lagWt w p * w p ^ k) = ∑ i : Fin (Fintype.card V), lagWt (w ∘ e) i * (w (e i)) ^ k := by
    symm
    refine Finset.sum_bij (fun i _ => e i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.injective h)
      (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩)
      (fun i _ => by rw [lagWt_reindex])
  rw [hsum]
  exact lagrange_sum_pow_zero (by omega) hwe (by omega)

end Theorem15

section Theorem16

open scoped Matrix

/-- Fast O(1) `CharP 2` instance on `GenField N (ZMod 2)` via `genBaseHom`. -/
lemma charP_genField_zmod2 (N : ℕ) : CharP (GenField N (ZMod 2)) 2 :=
  (RingHom.charP_iff_charP (genBaseHom N (ZMod 2)) 2).mp inferInstance

end Theorem16

end Harborth.Tournaments
end
