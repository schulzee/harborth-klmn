/-
Paper 2 — Algebraic Coalescing Engine & Theorems 1.3, 1.5, 1.6, and 1.13
(`LaurentCoalescing.lean`)

Formalizes the complete characteristic-2 rational-function coalescing machinery over
`𝔽₂(w₁, ..., w_N)` (with automatic lift to `ℚ(w₁, ..., w_N)`), proving end-to-end:

  - **Section 1 (`Reg0`, `eval0`, `GenField`, & Char-2 → `ℚ` Lift):**
    Pure algebraic local ring `Reg0 K ⊆ RatFunc K` of univariate rational functions regular at `0`,
    ring homomorphism `eval0 : Reg0 K →+* K`, pole-factoring lemma `det_ne_zero_of_scaled_reg0`,
    generic function-field specialization `gen_det_ne_zero_of_witness`, and `ℤ → ℤ/2ℤ` lift to `ℚ(w)`.
  - **Section 2 (Bilinear Form `B_{N, L}`, Diagonal Reduction `B^{(3)}_{N, L}`, & Monomial-Parity Step 1):**
    Characteristic-2 Lagrange moment identities, exact symmetry & diagonal-sum formula
    `B(f, f) = ∑_p w_p (λ_p f(w_p, w_p))^2`, monomial-parity divisibility `(X + Y) ∣ f`,
    and unconditional reductions `biform_nondeg_of_b3_det_ne_zero` & `biform_nondeg_of_oddBordered_det_ne_zero`.
  - **Section 3 (Theorem 1.5):** Universal `e₂`-bordered coalescing identity (same-target &
    distinct-target), exact same-vertex reduction at `e₁ = s (e₂ + 1)`, and top `w_r`-coefficient
    `det H^{(s, e₂)}(E)`.
  - **Section 4 (Theorem 1.6, `CLEAN ACCEPT`):** Lemma 4 (`det (W̃ E) ≠ 0`), exact algebraic
    subspace necessity (`|R \ K| + e₂ r(K) < e₂(s + 1) → det H^{(s, e₂)}(E) = 0`), and
    Hermite–Lagrange block-Vandermonde sufficiency (`e₂` disjoint bases → `det H^{(s, e₂)}(E) ≠ 0`).
  - **Section 5 (Theorem 1.3):** Constructive partition extraction (Lemmas 2a & 2b via
    `RedeiPfaffianHalving.pfaffian_halving_mod2`), Lemma 5 (`det K ≠ 0`), and full Conjecture D
    at `e₂ = 1` for ALL even `N = 2t + 4` (`t ≥ 1`) and odd `N = 2t + 5` (`t ≥ 2`).
  - **Section 6 (Theorem 1.13):** End-to-end proof of Conjecture D for the ENTIRE infinite family
    `N = 4s + 5, (4s, 2)` (ALL `s ≥ 1`), combining `G4CycleParityThm112.g4_cycle_parity_thm`,
    Theorem 1.6, and the split-box `τ = t⁻⁴ → ∞` limit!

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
import TransitiveDetector
import RedeiPfaffianHalving
import G4CycleParity
import G4CycleParityThm112

open scoped BigOperators Matrix
open Polynomial

namespace Harborth.Paper2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Section 1: Pure Algebraic Coalescing Ring `Reg0 K ⊆ RatFunc K` & Generic Specialization -/

section Reg0Engine

variable {K : Type*} [Field K]

/-- A rational function `f ∈ RatFunc K` is regular at `0` if it admits a representation `p / q`
with `q(0) ≠ 0`. -/
def isReg0 (f : RatFunc K) : Prop :=
  ∃ p q : K[X], q.eval 0 ≠ 0 ∧
    f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q

private lemma isReg0_zero : isReg0 (0 : RatFunc K) :=
  ⟨0, 1, by simp, by simp⟩

private lemma isReg0_one : isReg0 (1 : RatFunc K) :=
  ⟨1, 1, by simp, by simp⟩

private lemma isReg0_add {f g : RatFunc K} (hf : isReg0 f) (hg : isReg0 g) : isReg0 (f + g) := by
  rcases hf with ⟨p₁, q₁, hq₁, rfl⟩
  rcases hg with ⟨p₂, q₂, hq₂, rfl⟩
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
  have h1 : algebraMap K[X] (RatFunc K) q₁ ≠ 0 := by
    intro h; exact hq₁ (by have := (RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm); simp [this])
  have h2 : algebraMap K[X] (RatFunc K) q₂ ≠ 0 := by
    intro h; exact hq₂ (by have := (RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm); simp [this])
  rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2]; ring

private lemma isReg0_neg {f : RatFunc K} (hf : isReg0 f) : isReg0 (-f) := by
  rcases hf with ⟨p, q, hq, rfl⟩
  exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

private lemma isReg0_mul {f g : RatFunc K} (hf : isReg0 f) (hg : isReg0 g) : isReg0 (f * g) := by
  rcases hf with ⟨p₁, q₁, hq₁, rfl⟩
  rcases hg with ⟨p₂, q₂, hq₂, rfl⟩
  exact ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], by rw [map_mul, map_mul, div_mul_div_comm]⟩

/-- The subring `Reg0 K ⊆ RatFunc K` of univariate rational functions regular at `X = 0`. -/
def Reg0 (K : Type*) [Field K] : Subring (RatFunc K) where
  carrier := {f | isReg0 f}
  zero_mem' := isReg0_zero
  one_mem' := isReg0_one
  add_mem' := isReg0_add
  neg_mem' := isReg0_neg
  mul_mem' := isReg0_mul

private lemma eval0_well_defined {p₁ q₁ p₂ q₂ : K[X]}
    (hq₁ : q₁.eval 0 ≠ 0) (hq₂ : q₂.eval 0 ≠ 0)
    (heq : algebraMap K[X] (RatFunc K) p₁ / algebraMap K[X] (RatFunc K) q₁ =
           algebraMap K[X] (RatFunc K) p₂ / algebraMap K[X] (RatFunc K) q₂) :
    p₁.eval 0 / q₁.eval 0 = p₂.eval 0 / q₂.eval 0 := by
  have h1 : algebraMap K[X] (RatFunc K) q₁ ≠ 0 := fun h =>
    hq₁ (by have := (RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm); simp [this])
  have h2 : algebraMap K[X] (RatFunc K) q₂ ≠ 0 := fun h =>
    hq₂ (by have := (RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm); simp [this])
  rw [div_eq_div_iff h1 h2, ← map_mul, ← map_mul] at heq
  have hpoly : p₁ * q₂ = p₂ * q₁ := RatFunc.algebraMap_injective K heq
  have hev := congrArg (Polynomial.eval 0) hpoly
  simp only [eval_mul] at hev
  exact (div_eq_div_iff hq₁ hq₂).mpr hev

private noncomputable def eval0Fun (x : Reg0 K) : K :=
  (Classical.choose x.2).eval 0 / (Classical.choose (Classical.choose_spec x.2)).eval 0

private lemma eval0Fun_of_div {x : Reg0 K} {p q : K[X]} (hq : q.eval 0 ≠ 0)
    (hx : x.1 = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    eval0Fun x = p.eval 0 / q.eval 0 := by
  have h := Classical.choose_spec (Classical.choose_spec x.2)
  exact eval0_well_defined h.1 hq (h.2.symm.trans hx)

/-- Evaluation at `0` as a pure algebraic ring homomorphism `eval0 : Reg0 K →+* K`. -/
noncomputable def eval0 : Reg0 K →+* K where
  toFun := eval0Fun
  map_one' := by
    have h := eval0Fun_of_div (x := (1 : Reg0 K)) (p := 1) (q := 1) (by simp) (by change (1 : RatFunc K) = _; simp)
    simpa using h
  map_zero' := by
    have h := eval0Fun_of_div (x := (0 : Reg0 K)) (p := 0) (q := 1) (by simp) (by change (0 : RatFunc K) = _; simp)
    simpa using h
  map_add' x y := by
    rcases x.2 with ⟨px, qx, hqx, hx⟩
    rcases y.2 with ⟨py, qy, hqy, hy⟩
    have hqx0 : algebraMap K[X] (RatFunc K) qx ≠ 0 := fun h =>
      hqx (by have := (RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm); simp [this])
    have hqy0 : algebraMap K[X] (RatFunc K) qy ≠ 0 := fun h =>
      hqy (by have := (RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm); simp [this])
    have hcomb : (x + y : Reg0 K).1 =
        algebraMap K[X] (RatFunc K) (px * qy + py * qx) / algebraMap K[X] (RatFunc K) (qx * qy) := by
      change x.1 + y.1 = _
      rw [hx, hy, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hqx0 hqy0]; ring
    rw [eval0Fun_of_div hqx hx, eval0Fun_of_div hqy hy, eval0Fun_of_div (by simp [hqx, hqy]) hcomb]
    simp only [eval_add, eval_mul]
    rw [div_add_div _ _ hqx hqy]; ring
  map_mul' x y := by
    rcases x.2 with ⟨px, qx, hqx, hx⟩
    rcases y.2 with ⟨py, qy, hqy, hy⟩
    have hcomb : (x * y : Reg0 K).1 =
        algebraMap K[X] (RatFunc K) (px * py) / algebraMap K[X] (RatFunc K) (qx * qy) := by
      change x.1 * y.1 = _
      rw [hx, hy, map_mul, map_mul, div_mul_div_comm]
    rw [eval0Fun_of_div hqx hx, eval0Fun_of_div hqy hy, eval0Fun_of_div (by simp [hqx, hqy]) hcomb]
    simp only [eval_mul, div_mul_div_comm]

lemma eval0_of_div {x : Reg0 K} {p q : K[X]} (hq : q.eval 0 ≠ 0)
    (hx : x.1 = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    eval0 x = p.eval 0 / q.eval 0 :=
  eval0Fun_of_div hq hx

/-- Embed a constant `c : K` into `Reg0 K`. -/
noncomputable def C0 (c : K) : Reg0 K :=
  ⟨algebraMap K (RatFunc K) c,
   ⟨Polynomial.C c, 1, by simp, by
     rw [map_one, div_one, RatFunc.algebraMap_C]; rfl⟩⟩

@[simp] lemma C0_val (c : K) : (C0 c : RatFunc K) = algebraMap K (RatFunc K) c := rfl

@[simp] lemma eval0_C0 (c : K) : eval0 (C0 c) = c := by
  have h := eval0_of_div (x := C0 c) (p := Polynomial.C c) (q := 1) (by simp)
    (by change algebraMap K (RatFunc K) c = _; rw [map_one, div_one, RatFunc.algebraMap_C]; rfl)
  simpa using h

/-- The coalescing parameter `ε = RatFunc.X` inside `Reg0 K`. -/
noncomputable def eps0 : Reg0 K :=
  ⟨RatFunc.X, ⟨Polynomial.X, 1, by simp, by rw [map_one, div_one]; rfl⟩⟩

@[simp] lemma eps0_val : (eps0 (K := K) : RatFunc K) = RatFunc.X := rfl

@[simp] lemma eval0_eps0 : eval0 (eps0 (K := K)) = 0 := by
  have h := eval0_of_div (x := eps0 (K := K)) (p := Polynomial.X) (q := 1) (by simp)
    (by change RatFunc.X = _; rw [map_one, div_one]; rfl)
  simpa using h

lemma eps0_ne_zero : (eps0 (K := K) : RatFunc K) ≠ 0 := RatFunc.X_ne_zero

/-- Any element `x ∈ Reg0 K` with `eval0 x ≠ 0` is invertible inside `Reg0 K`! -/
noncomputable def invReg0 (x : Reg0 K) (hx : eval0 x ≠ 0) : Reg0 K :=
  ⟨x.1⁻¹, by
    rcases x.2 with ⟨p, q, hq, heq⟩
    have hp0 : p.eval 0 ≠ 0 := by
      have hev := eval0_of_div hq heq
      rw [hev] at hx
      exact left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hx)
    exact ⟨q, p, hp0, by rw [heq, inv_div]⟩⟩

@[simp] lemma invReg0_val (x : Reg0 K) (hx : eval0 x ≠ 0) :
    (invReg0 x hx : RatFunc K) = x.1⁻¹ := rfl

@[simp] lemma eval0_invReg0 (x : Reg0 K) (hx : eval0 x ≠ 0) :
    eval0 (invReg0 x hx) = (eval0 x)⁻¹ := by
  have hmul : x * invReg0 x hx = 1 := by
    apply Subtype.ext
    change x.1 * x.1⁻¹ = 1
    have hx0 : x.1 ≠ 0 := fun h => hx (by
      have : x = 0 := Subtype.ext h; rw [this, map_zero])
    exact mul_inv_cancel₀ hx0
  have hev := congrArg eval0 hmul
  rw [map_mul, map_one] at hev
  exact eq_inv_of_mul_eq_one_right hev

/-- If a matrix `A` over `Reg0 K` has `(A.map eval0).det ≠ 0`, then `A` is nonsingular in `RatFunc K`. -/
theorem det_ne_zero_of_eval0_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (Reg0 K)) (hdet : (A.map eval0).det ≠ 0) :
    (A.map (Reg0 K).subtype).det ≠ 0 := by
  intro hzero
  have hdet0 : eval0 A.det = 0 := by
    have hsub : (Reg0 K).subtype A.det = 0 := by
      rw [RingHom.map_det]
      exact hzero
    have : A.det = 0 := Subtype.ext hsub
    rw [this, map_zero]
  rw [RingHom.map_det] at hdet0
  exact hdet hdet0

/-- **Master Pole-Factoring Lemma:**
If `U * M * V = A.map (Reg0 K).subtype` in `RatFunc K` and
`(A.map eval0).det ≠ 0`, then `M.det ≠ 0` in `RatFunc K`! -/
theorem det_ne_zero_of_scaled_reg0 {n : Type*} [Fintype n] [DecidableEq n]
    (M U V : Matrix n n (RatFunc K)) (A : Matrix n n (Reg0 K))
    (heq : U * M * V = A.map (Reg0 K).subtype)
    (hdet0 : (A.map eval0).det ≠ 0) :
    M.det ≠ 0 := by
  have hA : (A.map (Reg0 K).subtype).det ≠ 0 := det_ne_zero_of_eval0_det_ne_zero A hdet0
  rw [← heq, Matrix.det_mul, Matrix.det_mul] at hA
  intro hM
  rw [hM, mul_zero, zero_mul] at hA
  exact hA rfl

end Reg0Engine

/-! ### Generic Function Field `GenField N R` & Char-2 → `ℚ` Lift -/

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

/-- For injective `w : Fin N → K` into a field `K`, `eval₂ f w (deltaAllPoly N R) ≠ 0`. -/
lemma eval₂_deltaAllPoly_ne_zero {N : ℕ} {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) {w : Fin N → K} (hw : Function.Injective w) :
    MvPolynomial.eval₂ f w (deltaAllPoly N R) ≠ 0 := by
  unfold deltaAllPoly
  rw [MvPolynomial.eval₂_prod]
  refine Finset.prod_ne_zero_iff.mpr (fun p _ => ?_)
  rw [eval₂_deltaPoly]
  refine Finset.prod_ne_zero_iff.mpr (fun r hr => ?_)
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hr).1 (hw h.symm))

/-- **Char-2 → `ℚ` Polynomial Non-Vanishing Lift:**
If `P ∈ ℤ[w₀, ..., w_{N-1}]` has nonzero image under `ℤ → ℤ/2ℤ`, then its image in `GenField N ℚ`
is nonzero! -/
theorem rat_gen_ne_zero_of_zmod2_poly_ne_zero {N : ℕ} (P : MvPolynomial (Fin N) ℤ)
    (h2 : MvPolynomial.map (Int.castRingHom (ZMod 2)) P ≠ 0) :
    algebraMap (MvPolynomial (Fin N) ℚ) (GenField N ℚ)
      (MvPolynomial.map (Int.castRingHom ℚ) P) ≠ 0 := by
  intro hzero
  have hq : MvPolynomial.map (Int.castRingHom ℚ) P = 0 :=
    IsFractionRing.injective _ _ (hzero.trans (map_zero _).symm)
  have hZ : P = 0 := by
    ext m
    have hc := congrArg (MvPolynomial.coeff m) hq
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Int.coe_castRingHom, Int.cast_eq_zero] at hc
    exact hc
  rw [hZ, map_zero] at h2
  exact h2 rfl

/-- Over `GenField N (ZMod 2)`, if a polynomial `P ∈ (ZMod 2)[w₀, ..., w_{N-1}]` evaluates to a
nonzero value at SOME `w : Fin N → K` in SOME char-2 field `K`, then `P ≠ 0`! -/
theorem zmod2_poly_ne_zero_of_eval_ne_zero {N : ℕ} {K : Type*} [Field K] [CharP K 2]
    (P : MvPolynomial (Fin N) (ZMod 2)) (w : Fin N → K)
    (hne : MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) K) w P ≠ 0) :
    P ≠ 0 := by
  intro h0
  rw [h0, MvPolynomial.eval₂_zero] at hne
  exact hne rfl

end GenericFields

/-! ### Section 2: Characteristic-2 Bilinear Form `B_{N, L}`, `B^{(3)}_{N, L}`, & Monomial-Parity Step 1 -/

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
    (∑ p : Fin N, Harborth.Paper1.lagrangeWeight w p * (w p) ^ d) = 0 := by
  have hinterp := Harborth.Paper1.lagrange_interp_eq hw hN (P := (Polynomial.X : K[X]) ^ d)
    (by rw [Polynomial.natDegree_X_pow]; omega)
  have hcoeff := congrArg (fun P : K[X] => P.coeff (N - 1)) hinterp
  rw [Polynomial.coeff_X_pow, if_neg (by omega : N - 1 ≠ d)] at hcoeff
  rw [Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ p : Fin N,
      (Polynomial.C ((Polynomial.X ^ d).eval (w p) * Harborth.Paper1.lagrangeWeight w p) *
        Harborth.Paper1.nodal w p).coeff (N - 1) =
      Harborth.Paper1.lagrangeWeight w p * (w p) ^ d := fun p => by
    rw [Polynomial.coeff_C_mul, Harborth.Paper1.nodal_coeff_top, mul_one, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm]
  simp_rw [hterm] at hcoeff
  exact hcoeff.symm

/-- Exact top Lagrange moment: for `N ≥ 1`, `∑ p : Fin N, lagrangeWeight w p * (w p) ^ (N - 1) = 1`! -/
lemma lagrange_sum_pow_top {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {w : Fin N → K} (hw : Function.Injective w) :
    (∑ p : Fin N, Harborth.Paper1.lagrangeWeight w p * (w p) ^ (N - 1)) = 1 := by
  have hinterp := Harborth.Paper1.lagrange_interp_eq hw hN (P := (Polynomial.X : K[X]) ^ (N - 1))
    (by rw [Polynomial.natDegree_X_pow])
  have hcoeff := congrArg (fun P : K[X] => P.coeff (N - 1)) hinterp
  rw [Polynomial.coeff_X_pow, if_pos rfl, Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ p : Fin N,
      (Polynomial.C ((Polynomial.X ^ (N - 1)).eval (w p) * Harborth.Paper1.lagrangeWeight w p) *
        Harborth.Paper1.nodal w p).coeff (N - 1) =
      Harborth.Paper1.lagrangeWeight w p * (w p) ^ (N - 1) := fun p => by
    rw [Polynomial.coeff_C_mul, Harborth.Paper1.nodal_coeff_top, mul_one, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm]
  simp_rw [hterm] at hcoeff
  exact hcoeff.symm

/-- Lift a `ZMod 2` tournament adjacency entry into ANY ring `K` (`0 ↦ 0`, `1 ↦ 1`). -/
def tourEntry {K : Type*} [Ring K] (z : ZMod 2) : K :=
  if z = 1 then 1 else 0

@[simp] lemma tourEntry_zero {K : Type*} [Ring K] : tourEntry (K := K) 0 = 0 := by
  simp [tourEntry]

@[simp] lemma tourEntry_one {K : Type*} [Ring K] : tourEntry (K := K) 1 = 1 := by
  simp [tourEntry]

lemma tourEntry_zmod2 (z : ZMod 2) : tourEntry (K := ZMod 2) z = z := by
  revert z; decide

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
        Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
        (w p - w q) * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1)

/-- The diagonal-reduced alternating form `B^{(3)}_{N, L}` on `P_{d, e₂'}`:
`B^{(3)}(h, k) = ∑_{p, q} L_{pq} λ_p λ_q (w_p - w_q)^3 h(w_p, w_q) k(w_q, w_p)`. -/
noncomputable def b3Mat {K : Type*} [Field K] {N : ℕ} (L : Tournament (Fin N))
    (w : Fin N → K) (d e₂' : ℕ) :
    Matrix (Fin (d + 1) × Fin (e₂' + 1)) (Fin (d + 1) × Fin (e₂' + 1)) K :=
  Matrix.of fun ab cd =>
    ∑ p : Fin N, ∑ q : Fin N,
      tourEntry (K := K) (L.adj p q) *
        Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
        (w p - w q) ^ 3 * w p ^ (ab.1.1 + cd.2.1) * w q ^ (ab.2.1 + cd.1.1)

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
          Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
          (w p - w q) * evalBivar f (w p) (w q) * evalBivar g (w q) (w p) := by
  unfold dotProduct Matrix.mulVec biformMat
  simp only [Matrix.of_apply, dotProduct]
  exact bivar_pairing_sum (fun p q => tourEntry (K := K) (L.adj p q) *
    Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q * (w p - w q)) w f g

/-- Same bilinear pairing identity for `b3Mat`. -/
lemma b3Mat_quad {K : Type*} [Field K] {N : ℕ} (L : Tournament (Fin N))
    (w : Fin N → K) (d e₂' : ℕ) (h k : Fin (d + 1) × Fin (e₂' + 1) → K) :
    dotProduct h ((b3Mat L w d e₂').mulVec k) =
      ∑ p : Fin N, ∑ q : Fin N,
        tourEntry (K := K) (L.adj p q) *
          Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
          (w p - w q) ^ 3 * evalBivar h (w p) (w q) * evalBivar k (w q) (w p) := by
  unfold dotProduct Matrix.mulVec b3Mat
  simp only [Matrix.of_apply, dotProduct]
  exact bivar_pairing_sum (fun p q => tourEntry (K := K) (L.adj p q) *
    Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q * (w p - w q) ^ 3) w h k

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

noncomputable def b3PolyMat {N : ℕ} (R : Type*) [CommRing R] (L : Tournament (Fin N))
    (d e₂' : ℕ) :
    Matrix (Fin (d + 1) × Fin (e₂' + 1)) (Fin (d + 1) × Fin (e₂' + 1)) (MvPolynomial (Fin N) R) :=
  Matrix.of fun ab cd =>
    ∑ p : Fin N, ∑ q : Fin N,
      MvPolynomial.C (tourEntry (K := R) (L.adj p q)) *
        deltaComplPoly N R p * deltaComplPoly N R q *
        (MvPolynomial.X p - MvPolynomial.X q) ^ 3 *
        MvPolynomial.X p ^ (ab.1.1 + cd.2.1) * MvPolynomial.X q ^ (ab.2.1 + cd.1.1)

lemma eval₂_deltaCompl_eq {N : ℕ} {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) {w : Fin N → K} (hw : Function.Injective w) (p : Fin N) :
    MvPolynomial.eval₂ f w (deltaComplPoly N R p) =
      MvPolynomial.eval₂ f w (deltaAllPoly N R) * Harborth.Paper1.lagrangeWeight w p := by
  have hmul := congrArg (MvPolynomial.eval₂ f w) (deltaPoly_mul_compl N R p)
  rw [MvPolynomial.eval₂_mul, eval₂_deltaPoly] at hmul
  have hne : (∏ r ∈ Finset.univ.erase p, (w p - w r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hr).1 (hw h.symm)))
  unfold Harborth.Paper1.lagrangeWeight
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

lemma b3PolyMat_eval₂ {N : ℕ} {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (L : Tournament (Fin N)) {w : Fin N → K} (hw : Function.Injective w)
    (d e₂' : ℕ) :
    (b3PolyMat R L d e₂').map (MvPolynomial.eval₂ f w) =
      (MvPolynomial.eval₂ f w (deltaAllPoly N R) ^ 2) • b3Mat L w d e₂' := by
  ext ab cd
  have hte : ∀ b : ZMod 2, MvPolynomial.eval₂ f w (MvPolynomial.C (tourEntry (K := R) b)) = tourEntry (K := K) b :=
    fun b => by rw [MvPolynomial.eval₂_C, tourEntry_map]
  simp only [Matrix.map_apply, b3PolyMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    b3Mat, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hte, eval₂_deltaCompl_eq f hw]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- **Master Specialization-to-Generic-and-`ℚ` Bridge for `B^{(3)}`:**
If there exists ANY char-2 field `K` and injective `w : Fin N → K` with `(b3Mat L w d e₂').det ≠ 0`,
then `(b3Mat L (genNodes N (ZMod 2)) d e₂').det ≠ 0` over `𝔽₂(w)` AND
`(b3Mat L (genNodes N ℚ) d e₂').det ≠ 0` over `ℚ(w)`! -/
theorem b3_gen_and_rat_of_char2_witness {N d e₂' : ℕ} (L : Tournament (Fin N))
    (h : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : Fin N → K),
      Function.Injective w ∧ (b3Mat L w d e₂').det ≠ 0) :
    (b3Mat L (genNodes N (ZMod 2)) d e₂').det ≠ 0 ∧
    (b3Mat L (genNodes N ℚ) d e₂').det ≠ 0 := by
  rcases h with ⟨K, _, _, w, hw, hdetK⟩
  let f2 : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have hP2_ne : (b3PolyMat (ZMod 2) L d e₂').det ≠ 0 := by
    apply zmod2_poly_ne_zero_of_eval_ne_zero _ w
    have hmap := congrArg Matrix.det (b3PolyMat_eval₂ f2 L hw d e₂')
    change ((b3PolyMat (ZMod 2) L d e₂').map (MvPolynomial.eval₂Hom f2 w)).det = _ at hmap
    rw [map_det_eq, Matrix.det_smul] at hmap
    change MvPolynomial.eval₂Hom f2 w (b3PolyMat (ZMod 2) L d e₂').det ≠ 0
    rw [hmap]
    refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 (eval₂_deltaAllPoly_ne_zero f2 hw))) hdetK
  have hgen2 : (b3Mat L (genNodes N (ZMod 2)) d e₂').det ≠ 0 := by
    have hmap := congrArg Matrix.det
      (b3PolyMat_eval₂ (genBaseHom N (ZMod 2)) L (genNodes_injective N (ZMod 2)) d e₂')
    rw [eval₂_genNodes_eq_algebraMap (ZMod 2), map_det_eq, Matrix.det_smul] at hmap
    intro h0
    rw [h0, mul_zero] at hmap
    exact hP2_ne (IsFractionRing.injective _ _ (hmap.trans (map_zero _).symm))
  have hgenQ : (b3Mat L (genNodes N ℚ) d e₂').det ≠ 0 := by
    have hmod2 : MvPolynomial.map (Int.castRingHom (ZMod 2)) (b3PolyMat ℤ L d e₂').det =
        (b3PolyMat (ZMod 2) L d e₂').det := by
      rw [← map_det_eq]
      congr 1; ext ab cd
      simp only [Matrix.map_apply, b3PolyMat, Matrix.of_apply, map_sum, map_mul, map_sub, map_pow,
        MvPolynomial.map_X, tourEntry_map, map_deltaComplPoly]
    have hQ_poly := rat_gen_ne_zero_of_zmod2_poly_ne_zero (b3PolyMat ℤ L d e₂').det (by rw [hmod2]; exact hP2_ne)
    have hQ_mat : MvPolynomial.map (Int.castRingHom ℚ) (b3PolyMat ℤ L d e₂').det =
        (b3PolyMat ℚ L d e₂').det := by
      rw [← map_det_eq]
      congr 1; ext ab cd
      simp only [Matrix.map_apply, b3PolyMat, Matrix.of_apply, map_sum, map_mul, map_sub, map_pow,
        MvPolynomial.map_X, tourEntry_map, map_deltaComplPoly]
    rw [hQ_mat] at hQ_poly
    have hmap := congrArg Matrix.det
      (b3PolyMat_eval₂ (genBaseHom N ℚ) L (genNodes_injective N ℚ) d e₂')
    rw [eval₂_genNodes_eq_algebraMap ℚ, map_det_eq, Matrix.det_smul] at hmap
    intro h0
    rw [h0, mul_zero] at hmap
    exact hQ_poly hmap
  exact ⟨hgen2, hgenQ⟩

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

/-- **Step 1 Diagonal-Reduction Theorem (Theorem 1.1 Step 1, 100% Pure Algebra over `GenField N (ZMod 2)`):**
For ANY `N ≥ 3`, `e₁, e₂ ≥ 0` with `e₁ + e₂ + 3 = N`, and ANY tournament `L` on `Fin N`,
every `f ∈ ker (biformMat L (genNodes N (ZMod 2)) e₁ e₂)` vanishes on the diagonal `X = Y`, i.e.,
`∀ p, evalBivar f (w p) (w p) = 0`!
Consequently:
  1. If `e₂ = 0`, then `f = 0` (Theorem 1.1(2): `(N - 3, 0)` non-degeneracy for all `N ≥ 3`)!
  2. If `e₁ ≥ 1, e₂ ≥ 1` and `(b3Mat L (genNodes N (ZMod 2)) (e₁ - 1) (e₂ - 1)).det ≠ 0`, then
     `(biformMat L (genNodes N (ZMod 2)) e₁ e₂).det ≠ 0` AND `(biformMat L (genNodes N ℚ) e₁ e₂).det ≠ 0`! -/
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
        Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
        (w p - w q) * evalBivar f (w p) (w q) * evalBivar f (w q) (w p)) =
      ∑ p : Fin N, w p * (Harborth.Paper1.lagrangeWeight w p * evalBivar f (w p) (w p)) ^ 2 := by
    have h1 : (∑ p : Fin N, ∑ q : Fin N,
        tourEntry (K := K) (L.adj p q) *
          Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
          (w p - w q) * evalBivar f (w p) (w q) * evalBivar f (w q) (w p)) =
        ∑ p : Fin N, ∑ q : Fin N,
          if p = q then (0 : K)
          else Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
            w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) := by
      have hsplit : ∀ p q : Fin N,
          tourEntry (K := K) (L.adj p q) * Harborth.Paper1.lagrangeWeight w p *
            Harborth.Paper1.lagrangeWeight w q * (w p - w q) * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) =
          tourEntry (K := K) (L.adj p q) * Harborth.Paper1.lagrangeWeight w p *
            Harborth.Paper1.lagrangeWeight w q * w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) +
          tourEntry (K := K) (L.adj p q) * Harborth.Paper1.lagrangeWeight w p *
            Harborth.Paper1.lagrangeWeight w q * w q * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) := by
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
        calc tourEntry (L.adj p q) * Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
              w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) +
            tourEntry (L.adj q p) * Harborth.Paper1.lagrangeWeight w q * Harborth.Paper1.lagrangeWeight w p *
              w p * evalBivar f (w q) (w p) * evalBivar f (w p) (w q)
            = (tourEntry (L.adj p q) + tourEntry (L.adj q p)) * Harborth.Paper1.lagrangeWeight w p *
                Harborth.Paper1.lagrangeWeight w q * w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) := by ring
          _ = _ := by rw [hcomp, one_mul]
    rw [h1]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    -- Full sum over `q` vanishes by Lagrange since `deg_q(f(w_p, Y) * f(Y, w_p)) ≤ e₂ + e₁ = N - 3 < N - 1`!
    have hfull : (∑ q : Fin N,
        Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
        w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p)) = 0 := by
      calc
        (∑ q : Fin N,
            Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
            w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p))
          = ∑ q : Fin N, ∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1), ∑ cd : Fin (e₁ + 1) × Fin (e₂ + 1),
              (Harborth.Paper1.lagrangeWeight w p * w p * f ab * f cd * w p ^ (ab.1.1 + cd.2.1)) *
                (Harborth.Paper1.lagrangeWeight w q * w q ^ (ab.2.1 + cd.1.1)) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            unfold evalBivar
            conv_lhs => arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ab _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun cd _ => ?_
            rw [pow_add, pow_add]; ring
        _ = ∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1), ∑ cd : Fin (e₁ + 1) × Fin (e₂ + 1),
              (Harborth.Paper1.lagrangeWeight w p * w p * f ab * f cd * w p ^ (ab.1.1 + cd.2.1)) *
              (∑ q : Fin N, Harborth.Paper1.lagrangeWeight w q * w q ^ (ab.2.1 + cd.1.1)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ab _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun cd _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by
            refine Finset.sum_eq_zero (fun ab _ => Finset.sum_eq_zero (fun cd _ => ?_))
            rw [lagrange_sum_pow_zero (by omega) hw (by omega), mul_zero]
    have hsplit_p : (∑ q : Fin N,
        if p = q then (0 : K)
        else Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
          w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p)) +
        w p * (Harborth.Paper1.lagrangeWeight w p * evalBivar f (w p) (w p)) ^ 2 =
      ∑ q : Fin N,
        Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
        w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      simp only [↓reduceIte, zero_add]
      have her : (∑ q ∈ Finset.univ.erase p,
          if p = q then (0 : K)
          else Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
            w p * evalBivar f (w p) (w q) * evalBivar f (w q) (w p)) =
          ∑ q ∈ Finset.univ.erase p,
            Harborth.Paper1.lagrangeWeight w p * Harborth.Paper1.lagrangeWeight w q *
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
      ∀ p : Fin N, algebraMap R K (P p) = algebraMap R K D * (Harborth.Paper1.lagrangeWeight w p * evalBivar f (w p) (w p)) := by
    -- Express each `λ_p * f(w_p, w_p) = num_p / den_p` with `den_p ≠ 0`, then take `D = ∏_q den_q`!
    have hex : ∀ p : Fin N, ∃ (num den : R), den ≠ 0 ∧
        Harborth.Paper1.lagrangeWeight w p * evalBivar f (w p) (w p) = algebraMap R K num / algebraMap R K den := by
      intro p
      rcases IsFractionRing.div_surjective (A := R) (Harborth.Paper1.lagrangeWeight w p * evalBivar f (w p) (w p)) with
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
        (algebraMap R K D) ^ 2 * (w p * (Harborth.Paper1.lagrangeWeight w p * evalBivar f (w p) (w p)) ^ 2) := fun p => by
      rw [map_mul, map_pow, hPeq p]
      change w p * (algebraMap R K D * (Harborth.Paper1.lagrangeWeight w p * evalBivar f (w p) (w p))) ^ 2 = _
      ring
    simp_rw [hterm, ← Finset.mul_sum, hff, mul_zero]
  have hP0 := sum_X_mul_sq_eq_zero P hpoly0
  intro p
  have h0 := hPeq p
  rw [hP0 p, map_zero] at h0
  have hD_neK : algebraMap R K D ≠ 0 := fun h => hDne (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have hmul0 : Harborth.Paper1.lagrangeWeight w p * evalBivar f (w p) (w p) = 0 :=
    (mul_eq_zero.mp h0.symm).resolve_left hD_neK
  exact (mul_eq_zero.mp hmul0).resolve_left (Harborth.Paper1.lagrangeWeight_ne_zero hw p)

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
  have hdiag_zero : diagPoly = 0 := Harborth.Paper1.eq_zero_of_eval_eq_zero hw hdiag_deg hdiag_eval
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

/-- **End-to-End Reduction from `B^{(3)}` to `B_{N, L}` (Over BOTH `𝔽₂(w)` AND `ℚ(w)`!):**
For ANY `N ≥ 5`, `e₁ ≥ 1, e₂ ≥ 1` with `e₁ + e₂ + 3 = N`, and ANY tournament `L` on `Fin N`:
if `(b3Mat L (genNodes N (ZMod 2)) (e₁ - 1) (e₂ - 1)).det ≠ 0`, then:
  - `(biformMat L (genNodes N (ZMod 2)) e₁ e₂).det ≠ 0` over `𝔽₂(w₁, ..., w_N)`, AND
  - `(biformMat L (genNodes N ℚ) e₁ e₂).det ≠ 0` over `ℚ(w₁, ..., w_N)`! -/
theorem biform_nondeg_of_b3_det_ne_zero {N e₁ e₂ : ℕ} (h1 : 1 ≤ e₁) (h2 : 1 ≤ e₂)
    (hN : e₁ + e₂ + 3 = N) (L : Tournament (Fin N))
    (hb3 : (b3Mat L (genNodes N (ZMod 2)) (e₁ - 1) (e₂ - 1)).det ≠ 0) :
    (biformMat L (genNodes N (ZMod 2)) e₁ e₂).det ≠ 0 ∧
    (biformMat L (genNodes N ℚ) e₁ e₂).det ≠ 0 := by
  let K := GenField N (ZMod 2)
  let w := genNodes N (ZMod 2)
  have hw : Function.Injective w := genNodes_injective N (ZMod 2)
  -- First prove `det (biformMat L w e₁ e₂) ≠ 0` by showing its kernel is `{0}`!
  have hdet2 : (biformMat L w e₁ e₂).det ≠ 0 := by
    by_contra hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨f, hfne, hf0⟩
    have hdiag := biform_diag_zero_of_ker hN L f hf0
    rcases (bivar_factor_diag (by omega) hw f hdiag).2 h1 h2 with ⟨h, hfac, hh0_imp⟩
    -- Re-index `h : Fin e₁ × Fin e₂ → K` to `h' : Fin ((e₁ - 1) + 1) × Fin ((e₂ - 1) + 1) → K`
    let h' : Fin ((e₁ - 1) + 1) × Fin ((e₂ - 1) + 1) → K :=
      fun ab => h (⟨ab.1.1, by omega⟩, ⟨ab.2.1, by omega⟩)
    have hfac' : ∀ x y : K, evalBivar f x y = (x - y) * evalBivar h' x y := fun x y => by
      rw [hfac x y]; congr 1
      unfold evalBivar
      refine Finset.sum_bij (fun ab _ => (⟨ab.1.1, by omega⟩, ⟨ab.2.1, by omega⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ heq => Prod.ext (Fin.ext (congrArg (fun p => p.1.1) heq)) (Fin.ext (congrArg (fun p => p.2.1) heq)))
        (fun ab _ => ⟨(⟨ab.1.1, by omega⟩, ⟨ab.2.1, by omega⟩), Finset.mem_univ _,
          Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩)
        (fun ab _ => rfl)
    -- Show `b3Mat.mulVec h' = 0` by testing against `(X - Y) * X^c Y^d` (`c < e₁, d < e₂`)!
    have hb3_zero : (b3Mat L w (e₁ - 1) (e₂ - 1)).mulVec h' = 0 := by
      funext cd
      -- Build `g : Fin (e₁ + 1) × Fin (e₂ + 1) → K` representing `(X - Y) * X^cd.1 Y^cd.2`!
      let g : Fin (e₁ + 1) × Fin (e₂ + 1) → K := fun ab =>
        (if ab.1.1 = cd.1.1 + 1 ∧ ab.2.1 = cd.2.1 then (1 : K) else 0) -
        (if ab.1.1 = cd.1.1 ∧ ab.2.1 = cd.2.1 + 1 then 1 else 0)
      have hg_eval : ∀ x y : K, evalBivar g x y = (x - y) * x ^ cd.1.1 * y ^ cd.2.1 := fun x y => by
        unfold evalBivar g
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hs1 : (∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1),
            (if ab.1.1 = cd.1.1 + 1 ∧ ab.2.1 = cd.2.1 then (1 : K) else 0) * x ^ ab.1.1 * y ^ ab.2.1) =
            x ^ (cd.1.1 + 1) * y ^ cd.2.1 := by
          let t1 : Fin (e₁ + 1) × Fin (e₂ + 1) := (⟨cd.1.1 + 1, by omega⟩, ⟨cd.2.1, by omega⟩)
          rw [Finset.sum_eq_single t1]
          · simp [t1]
          · intro ab _ hne
            have hcond : ¬ (ab.1.1 = cd.1.1 + 1 ∧ ab.2.1 = cd.2.1) := fun ⟨h1', h2'⟩ =>
              hne (Prod.ext (Fin.ext h1') (Fin.ext h2'))
            simp [hcond]
          · intro h; exact absurd (Finset.mem_univ t1) h
        have hs2 : (∑ ab : Fin (e₁ + 1) × Fin (e₂ + 1),
            (if ab.1.1 = cd.1.1 ∧ ab.2.1 = cd.2.1 + 1 then (1 : K) else 0) * x ^ ab.1.1 * y ^ ab.2.1) =
            x ^ cd.1.1 * y ^ (cd.2.1 + 1) := by
          let t2 : Fin (e₁ + 1) × Fin (e₂ + 1) := (⟨cd.1.1, by omega⟩, ⟨cd.2.1 + 1, by omega⟩)
          rw [Finset.sum_eq_single t2]
          · simp [t2]
          · intro ab _ hne
            have hcond : ¬ (ab.1.1 = cd.1.1 ∧ ab.2.1 = cd.2.1 + 1) := fun ⟨h1', h2'⟩ =>
              hne (Prod.ext (Fin.ext h1') (Fin.ext h2'))
            simp [hcond]
          · intro h; exact absurd (Finset.mem_univ t2) h
        rw [hs1, hs2, pow_succ, pow_succ]; ring
      -- Note `biformMat` is symmetric in char 2? Actually `dotProduct f (B *ᵥ g)` vs `dotProduct g (B *ᵥ f)`:
      -- Wait: `hf0` says `B *ᵥ f = 0`, so `dotProduct g (B *ᵥ f) = 0`!
      have hdot0 : dotProduct g ((biformMat L w e₁ e₂).mulVec f) = 0 := by rw [hf0, dotProduct_zero]
      rw [biformMat_quad] at hdot0
      -- Express `((b3Mat L w (e₁ - 1) (e₂ - 1)).mulVec h') cd` as `dotProduct (Pi.single cd 1) (b3Mat *ᵥ h')`!
      have hb3_cd : ((b3Mat L w (e₁ - 1) (e₂ - 1)).mulVec h') cd =
          dotProduct (Pi.single cd (1 : K)) ((b3Mat L w (e₁ - 1) (e₂ - 1)).mulVec h') := by
        simp [dotProduct, Pi.single_apply]
      rw [hb3_cd, b3Mat_quad]
      have hsingle : ∀ x y : K, evalBivar (Pi.single cd (1 : K)) x y = x ^ cd.1.1 * y ^ cd.2.1 := fun x y => by
        unfold evalBivar
        rw [Finset.sum_eq_single cd]
        · simp
        · intro ab _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ cd) h
      have heq_sum : (∑ p : Fin N, ∑ q : Fin N,
            tourEntry (K := K) (L.adj p q) * Harborth.Paper1.lagrangeWeight w p *
              Harborth.Paper1.lagrangeWeight w q * (w p - w q) ^ 3 *
              evalBivar (Pi.single cd (1 : K)) (w p) (w q) * evalBivar h' (w q) (w p)) =
          ∑ p : Fin N, ∑ q : Fin N,
            tourEntry (K := K) (L.adj p q) * Harborth.Paper1.lagrangeWeight w p *
              Harborth.Paper1.lagrangeWeight w q * (w p - w q) *
              evalBivar g (w p) (w q) * evalBivar f (w q) (w p) := by
        refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
        rw [hsingle, hg_eval, hfac']
        -- In char 2, `w q - w p = w p - w q`, so `(w p - w q) * (w p - w q) * (w q - w p) = (w p - w q)^3`!
        have hqp : w q - w p = w p - w q := by rw [char2_sub_eq_add, char2_sub_eq_add, add_comm]
        rw [hqp]; ring
      rw [heq_sum, hdot0]; rfl
    have hh'_zero : h' = 0 := by
      by_contra hne
      exact hb3 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨h', hne, hb3_zero⟩)
    have hh_zero : h = 0 := by
      funext ⟨a, b⟩
      have := congrFun hh'_zero (⟨a.1, by omega⟩, ⟨b.1, by omega⟩)
      exact this
    exact hfne (hh0_imp hh_zero)
  -- Lift `hdet2` to `ℚ(w)` via `biformPolyMat`!
  have hP2_ne : (biformPolyMat (ZMod 2) L e₁ e₂).det ≠ 0 := by
    have hmap := congrArg Matrix.det
      (biformPolyMat_eval₂ (genBaseHom N (ZMod 2)) L hw e₁ e₂)
    rw [eval₂_genNodes_eq_algebraMap (ZMod 2), map_det_eq, Matrix.det_smul] at hmap
    intro h0
    rw [h0, map_zero] at hmap
    have hDne : (MvPolynomial.eval₂ (genBaseHom N (ZMod 2)) w (deltaAllPoly N (ZMod 2)) ^ 2) ^
        Fintype.card (Fin (e₁ + 1) × Fin (e₂ + 1)) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero 2 (eval₂_deltaAllPoly_ne_zero _ hw))
    rw [eval₂_genNodes_eq_algebraMap (ZMod 2)] at hDne
    exact mul_ne_zero hDne hdet2 hmap.symm
  have hdetQ : (biformMat L (genNodes N ℚ) e₁ e₂).det ≠ 0 := by
    have hmod2 : MvPolynomial.map (Int.castRingHom (ZMod 2)) (biformPolyMat ℤ L e₁ e₂).det =
        (biformPolyMat (ZMod 2) L e₁ e₂).det := by
      rw [← map_det_eq]
      congr 1; ext ab cd
      simp only [Matrix.map_apply, biformPolyMat, Matrix.of_apply, map_sum, map_mul, map_sub, map_pow,
        MvPolynomial.map_X, tourEntry_map, map_deltaComplPoly]
    have hQ_poly := rat_gen_ne_zero_of_zmod2_poly_ne_zero (biformPolyMat ℤ L e₁ e₂).det (by rw [hmod2]; exact hP2_ne)
    have hQ_mat : MvPolynomial.map (Int.castRingHom ℚ) (biformPolyMat ℤ L e₁ e₂).det =
        (biformPolyMat ℚ L e₁ e₂).det := by
      rw [← map_det_eq]
      congr 1; ext ab cd
      simp only [Matrix.map_apply, biformPolyMat, Matrix.of_apply, map_sum, map_mul, map_sub, map_pow,
        MvPolynomial.map_X, tourEntry_map, map_deltaComplPoly]
    rw [hQ_mat] at hQ_poly
    have hmap := congrArg Matrix.det
      (biformPolyMat_eval₂ (genBaseHom N ℚ) L (genNodes_injective N ℚ) e₁ e₂)
    rw [eval₂_genNodes_eq_algebraMap ℚ, map_det_eq, Matrix.det_smul] at hmap
    intro h0
    rw [h0, mul_zero] at hmap
    exact hQ_poly hmap
  exact ⟨hdet2, hdetQ⟩

end BilinearForms

/-! ### Section 3: Theorem 1.5 (Universal `e₂`-Bordered Coalescing, Distinct-Target Extension, Same-Vertex Reduction, & Top `w_r`-Coefficient) -/

section Theorem15

open scoped Matrix

/-- Characteristic-2 transfer to `RatFunc K` and `Reg0 K`. -/
instance charP_ratFunc {K : Type*} [Field K] [CharP K 2] : CharP (RatFunc K) 2 :=
  (RingHom.charP_iff_charP (algebraMap K (RatFunc K)) 2).mp inferInstance

instance charP_reg0 {K : Type*} [Field K] [CharP K 2] : CharP (Reg0 K) 2 := by
  constructor; intro x
  rw [← CharP.cast_eq_zero_iff (RatFunc K) 2 x]
  exact ⟨fun h => by rw [← map_natCast (Reg0 K).subtype, h, map_zero],
         fun h => (Reg0 K).subtype_injective (by rw [map_natCast, map_zero]; exact h)⟩

lemma tourEntry_add {K : Type*} [Ring K] [CharP K 2] (a b : ZMod 2) :
    tourEntry (K := K) (a + b) = tourEntry a + tourEntry b := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
    simp [tourEntry, char2_add_self]

/-- Induced subtournament on any subtype `{v : V // P v}`. -/
def inducedTournament {V : Type*} (L : Tournament V) (P : V → Prop) :
    Tournament {v : V // P v} where
  adj u v := L.adj u.1 v.1
  irrefl u := L.irrefl u.1
  complete _ _ h := L.complete _ _ (fun h' => h (Subtype.ext h'))

/-- General Lagrange weight on any finite vertex set `V`. -/
noncomputable def lagWt {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (w : V → K) (p : V) : K :=
  (∏ r ∈ Finset.univ.erase p, (w p - w r))⁻¹

lemma lagWt_eq_lagrangeWeight {N : ℕ} {K : Type*} [Field K] (w : Fin N → K) (p : Fin N) :
    lagWt w p = Harborth.Paper1.lagrangeWeight w p := rfl

lemma lagWt_ne_zero {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    {w : V → K} (hw : Function.Injective w) (p : V) : lagWt w p ≠ 0 := by
  unfold lagWt
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (hw h.symm)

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

/-- **Unified Bordered Alternating Matrix `M(V, L; d, e₂; anchor, ind, delta)`** (covers Theorem 1.5(1)–(2),
its distinct-target extension for Theorem 1.13, and Theorem 1.3 even!):
- Box block on `Fin (d + 1) × Fin e₂`: `B^{(3)}_{V, L}` in char 2.
- Border block on `(Fin (d + 1) × Fin e₂) × (Fin k × Fin e₂)`: `ℓ_{ind c, m}^{(V)}` anchored at `anchor c`.
- Corner block on `(Fin k × Fin e₂) × (Fin k × Fin e₂)`: cross-pole corner `delta c₁ c₂ * (w_{r₁} + w_{r₂})^3 * w_{r₂}^{m₁} * w_{r₁}^{m₂}`. -/
noncomputable def boxBlock {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (L : Tournament V) (w : V → K) (d e₂ : ℕ) :
    Matrix (Fin (d + 1) × Fin e₂) (Fin (d + 1) × Fin e₂) K :=
  Matrix.of fun ij ij' =>
    ∑ p : V, ∑ q : V,
      tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
        (w p + w q) ^ 3 * w p ^ (ij.1.1 + ij'.2.1) * w q ^ (ij.2.1 + ij'.1.1)

noncomputable def borderBlock {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (w : V → K) (d e₂ k : ℕ) (anchor : Fin k → V) (ind : Fin k → V → ZMod 2) :
    Matrix (Fin (d + 1) × Fin e₂) (Fin k × Fin e₂) K :=
  Matrix.of fun ij cm =>
    ∑ q : V,
      tourEntry (K := K) (ind cm.1 q) * lagWt w q *
        (w q + w (anchor cm.1)) ^ 3 * w q ^ (ij.1.1 + cm.2.1) * w (anchor cm.1) ^ ij.2.1

noncomputable def cornerBlock {V K : Type*} [Field K]
    (w : V → K) (e₂ k : ℕ) (anchor : Fin k → V) (delta : Fin k → Fin k → ZMod 2) :
    Matrix (Fin k × Fin e₂) (Fin k × Fin e₂) K :=
  Matrix.of fun cm₁ cm₂ =>
    tourEntry (K := K) (delta cm₁.1 cm₂.1) *
      (w (anchor cm₁.1) + w (anchor cm₂.1)) ^ 3 *
      w (anchor cm₂.1) ^ cm₁.2.1 * w (anchor cm₁.1) ^ cm₂.2.1

noncomputable def genBorderedMat {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (L : Tournament V) (w : V → K) (d e₂ k : ℕ)
    (anchor : Fin k → V) (ind : Fin k → V → ZMod 2) (delta : Fin k → Fin k → ZMod 2) :
    Matrix ((Fin (d + 1) × Fin e₂) ⊕ (Fin k × Fin e₂))
           ((Fin (d + 1) × Fin e₂) ⊕ (Fin k × Fin e₂)) K :=
  Matrix.fromBlocks (boxBlock L w d e₂) (borderBlock w d e₂ k anchor ind)
    (borderBlock w d e₂ k anchor ind)ᵀ (cornerBlock w e₂ k anchor delta)

/-- When `k = 0` and `V = Fin N`, `(genBorderedMat L w d (e₂' + 1) 0 ...).det = (b3Mat L w d e₂').det` in char 2. -/
lemma genBorderedMat_k0_det_eq_b3Mat {N d e₂' : ℕ} {K : Type*} [Field K] [CharP K 2]
    (L : Tournament (Fin N)) (w : Fin N → K) :
    (genBorderedMat L w d (e₂' + 1) 0 Fin.elim0 Fin.elim0 Fin.elim0).det =
      (b3Mat L w d e₂').det := by
  unfold genBorderedMat
  have hempty : IsEmpty (Fin 0 × Fin (e₂' + 1)) := inferInstance
  have h12 : borderBlock w d (e₂' + 1) 0 Fin.elim0 Fin.elim0 = 0 := by ext _ ⟨c, _⟩; exact Fin.elim0 c
  have h22 : (cornerBlock w (e₂' + 1) 0 Fin.elim0 Fin.elim0).det = 1 := Matrix.det_isEmpty
  rw [h12, Matrix.det_fromBlocks_zero₁₂, h22, mul_one]
  congr 1; ext ij ij'
  simp only [boxBlock, b3Mat, Matrix.of_apply, lagWt_eq_lagrangeWeight, char2_sub_eq_add]

/-! #### Coalescing Specialization `w_a = u, w_r = u + ε` in `Reg0 K ⊆ RatFunc K` -/

/-- Node specialization coalescing `a → r`: `w a = C0 u`, `w r = C0 u + eps0`, `w q = C0 (w0 q)`. -/
noncomputable def coalNodesReg0 {V K : Type*} [DecidableEq V] [Field K]
    {a r : V} (har : a ≠ r) (w0 : {v : V // v ≠ a} → K) (v : V) : Reg0 K :=
  if hva : v = a then C0 (w0 ⟨r, har.symm⟩)
  else if v = r then C0 (w0 ⟨r, har.symm⟩) + eps0
  else C0 (w0 ⟨v, hva⟩)

noncomputable def coalNodes {V K : Type*} [DecidableEq V] [Field K]
    {a r : V} (har : a ≠ r) (w0 : {v : V // v ≠ a} → K) (v : V) : RatFunc K :=
  (coalNodesReg0 har w0 v : RatFunc K)

lemma coalNodesReg0_a {V K : Type*} [DecidableEq V] [Field K]
    {a r : V} (har : a ≠ r) (w0 : {v : V // v ≠ a} → K) :
    coalNodesReg0 har w0 a = C0 (w0 ⟨r, har.symm⟩) := by simp [coalNodesReg0]

lemma coalNodesReg0_r {V K : Type*} [DecidableEq V] [Field K]
    {a r : V} (har : a ≠ r) (w0 : {v : V // v ≠ a} → K) :
    coalNodesReg0 har w0 r = C0 (w0 ⟨r, har.symm⟩) + eps0 := by
  simp [coalNodesReg0, har.symm]

lemma coalNodesReg0_other {V K : Type*} [DecidableEq V] [Field K]
    {a r : V} (har : a ≠ r) (w0 : {v : V // v ≠ a} → K) {q : V} (hqa : q ≠ a) (hqr : q ≠ r) :
    coalNodesReg0 har w0 q = C0 (w0 ⟨q, hqa⟩) := by
  simp [coalNodesReg0, hqa, hqr]

lemma eval0_coalNodesReg0_sub {V K : Type*} [DecidableEq V] [Field K]
    {a r : V} (har : a ≠ r) (w0 : {v : V // v ≠ a} → K) (q : {v : V // v ≠ a}) :
    eval0 (coalNodesReg0 har w0 q.1) = w0 q := by
  by_cases hqr : q.1 = r
  · have hq : q = ⟨r, har.symm⟩ := Subtype.ext hqr
    subst hq; rw [coalNodesReg0_r]; simp
  · rw [coalNodesReg0_other har w0 q.2 hqr]; simp

lemma coalNodes_injective {V K : Type*} [DecidableEq V] [Field K]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0) :
    Function.Injective (coalNodes har w0) := by
  intro x y hxy
  have hreg : coalNodesReg0 har w0 x = coalNodesReg0 har w0 y := Subtype.ext hxy
  have hev := congrArg eval0 hreg
  by_cases hxa : x = a <;> by_cases hya : y = a
  · rw [hxa, hya]
  · subst hxa
    by_cases hyr : y = r
    · rw [hyr, coalNodesReg0_a, coalNodesReg0_r] at hreg
      have : eps0 (K := K) = 0 := by
        have := congrArg (fun z : Reg0 K => z - C0 (w0 ⟨r, har.symm⟩)) hreg.symm
        simpa using this
      exact absurd (congrArg Subtype.val this) eps0_ne_zero
    · rw [coalNodesReg0_a, coalNodesReg0_other har w0 hya hyr, eval0_C0, eval0_C0] at hev
      exact absurd (congrArg Subtype.val (hw0 hev)).symm hyr
  · subst hya
    by_cases hxr : x = r
    · rw [hxr, coalNodesReg0_r, coalNodesReg0_a] at hreg
      have : eps0 (K := K) = 0 := by
        have := congrArg (fun z : Reg0 K => z - C0 (w0 ⟨r, har.symm⟩)) hreg
        simpa using this
      exact absurd (congrArg Subtype.val this) eps0_ne_zero
    · rw [coalNodesReg0_other har w0 hxa hxr, coalNodesReg0_a, eval0_C0, eval0_C0] at hev
      exact absurd (congrArg Subtype.val (hw0 hev)) hxr
  · rw [eval0_coalNodesReg0_sub har w0 ⟨x, hxa⟩, eval0_coalNodesReg0_sub har w0 ⟨y, hya⟩] at hev
    exact congrArg Subtype.val (hw0 hev)

/-- Exact `Reg0 K` factor for `eps0 * lagWt (coalNodes har w0) r`. -/
noncomputable def epsLagR {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0) : Reg0 K :=
  invReg0 (∏ v ∈ (Finset.univ : Finset {v : V // v ≠ a}).erase ⟨r, har.symm⟩,
      (C0 (w0 ⟨r, har.symm⟩ + w0 v) + eps0)) (by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
    simp only [map_add, eval0_C0, eval0_eps0, add_zero]
    rw [← char2_sub_eq_add]
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hv).1 (hw0 h.symm))

lemma eval0_epsLagR {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0) :
    eval0 (epsLagR har hw0) = lagWt w0 ⟨r, har.symm⟩ := by
  unfold epsLagR lagWt
  rw [eval0_invReg0, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [map_add, eval0_C0, eval0_eps0, add_zero, char2_sub_eq_add]

lemma epsLagR_val {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0) :
    (epsLagR har hw0 : RatFunc K) = (eps0 (K := K) : RatFunc K) * lagWt (coalNodes har w0) r := by
  let w := coalNodes har w0
  let r' : {v : V // v ≠ a} := ⟨r, har.symm⟩
  have hprod : (∏ v ∈ Finset.univ.erase r, (w r - w v)) =
      (eps0 (K := K) : RatFunc K) * ∏ v ∈ (Finset.univ : Finset {v : V // v ≠ a}).erase r',
        ((C0 (w0 r' + w0 v) + eps0 : Reg0 K) : RatFunc K) := by
    have ha_mem : a ∈ (Finset.univ : Finset V).erase r := Finset.mem_erase.mpr ⟨har, Finset.mem_univ a⟩
    rw [← Finset.mul_prod_erase _ _ ha_mem]
    congr 1
    · simp only [w, coalNodes, coalNodesReg0_r, coalNodesReg0_a, Subring.coe_add,
        char2_sub_eq_add]
      rw [add_assoc, add_comm (eps0 (K := K) : RatFunc K), ← add_assoc, char2_add_self, zero_add]
    · refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
        (fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun v hv => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
        (fun v hv => by
          have hva : v ≠ a := (Finset.mem_erase.mp hv).1
          have hvr : v ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp only [w, coalNodes, coalNodesReg0_r, coalNodesReg0_other har w0 hva hvr,
            Subring.coe_add, C0_val, map_add, char2_sub_eq_add]
          ring)
  unfold lagWt epsLagR
  rw [invReg0_val, hprod, mul_inv, SubmonoidClass.coe_finsetProd, ← mul_assoc,
    mul_inv_cancel₀ eps0_ne_zero, one_mul]

lemma epsLagA_val {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) (w0 : {v : V // v ≠ a} → K) :
    (C0 (lagWt w0 ⟨r, har.symm⟩) : RatFunc K) = (eps0 (K := K) : RatFunc K) * lagWt (coalNodes har w0) a := by
  let w := coalNodes har w0
  let r' : {v : V // v ≠ a} := ⟨r, har.symm⟩
  have hprod : (∏ v ∈ Finset.univ.erase a, (w a - w v)) =
      (eps0 (K := K) : RatFunc K) * (C0 (∏ v ∈ (Finset.univ : Finset {v : V // v ≠ a}).erase r', (w0 r' - w0 v)) : RatFunc K) := by
    have hr_mem : r ∈ (Finset.univ : Finset V).erase a := Finset.mem_erase.mpr ⟨har.symm, Finset.mem_univ r⟩
    rw [← Finset.mul_prod_erase _ _ hr_mem]
    congr 1
    · simp only [w, coalNodes, coalNodesReg0_a, coalNodesReg0_r, Subring.coe_add,
        char2_sub_eq_add]
      rw [← add_assoc, char2_add_self, zero_add]
    · rw [C0_val, map_prod]
      refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1⟩)
        (fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun v hv => ⟨v.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h), Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩, rfl⟩)
        (fun v hv => by
          have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
          have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp only [w, coalNodes, coalNodesReg0_a, coalNodesReg0_other har w0 hva hvr,
            C0_val, map_sub]; rfl)
  unfold lagWt
  rw [hprod, mul_inv, ← mul_assoc, mul_inv_cancel₀ eps0_ne_zero, one_mul, C0_val, map_inv₀, C0_val]

/-- Exact `Reg0 K` element for `lagWt (coalNodes har w0) q.1` when `q ≠ r'`. -/
noncomputable def lagOtherReg0 {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0)
    (q : {v : V // v ≠ a}) (hqr : q ≠ ⟨r, har.symm⟩) : Reg0 K :=
  C0 (lagWt w0 q) * invReg0 (C0 (w0 q + w0 ⟨r, har.symm⟩) + eps0) (by
    rw [map_add, eval0_C0, eval0_eps0, add_zero, ← char2_sub_eq_add]
    exact sub_ne_zero.mpr fun h => hqr (hw0 h))

lemma lagOtherReg0_val {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0)
    (q : {v : V // v ≠ a}) (hqr : q ≠ ⟨r, har.symm⟩) :
    (lagOtherReg0 har hw0 q hqr : RatFunc K) = lagWt (coalNodes har w0) q.1 := by
  let w := coalNodes har w0
  let r' : {v : V // v ≠ a} := ⟨r, har.symm⟩
  have hqr1 : q.1 ≠ r := fun h => hqr (Subtype.ext h)
  have hprod : (∏ v ∈ Finset.univ.erase q.1, (w q.1 - w v)) =
      (C0 (∏ v ∈ (Finset.univ : Finset {v : V // v ≠ a}).erase q, (w0 q - w0 v)) : RatFunc K) *
        ((C0 (w0 q + w0 r') + eps0 : Reg0 K) : RatFunc K) := by
    have hr_mem : r ∈ (Finset.univ : Finset V).erase q.1 := Finset.mem_erase.mpr ⟨hqr1.symm, Finset.mem_univ r⟩
    rw [← Finset.mul_prod_erase _ _ hr_mem, mul_comm]
    congr 1
    · -- Remaining product over `(univ.erase q.1).erase r`, where `a` maps to `r'`!
      rw [C0_val, map_prod]
      have ha_mem : a ∈ ((Finset.univ : Finset V).erase q.1).erase r :=
        Finset.mem_erase.mpr ⟨har, Finset.mem_erase.mpr ⟨q.2.symm, Finset.mem_univ a⟩⟩
      have hr'_mem : r' ∈ (Finset.univ : Finset {v : V // v ≠ a}).erase q :=
        Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_univ r'⟩
      rw [← Finset.mul_prod_erase _ _ ha_mem, ← Finset.mul_prod_erase _ _ hr'_mem]
      congr 1
      · simp only [w, coalNodes, coalNodesReg0_other har w0 q.2 hqr1, coalNodesReg0_a,
          C0_val, map_sub]; rfl
      · refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
          (fun v hv => by
            have hva : v ≠ a := (Finset.mem_erase.mp hv).1
            have hvr : v ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            have hvq : v ≠ q.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).1
            exact Finset.mem_erase.mpr ⟨fun h => hvr (congrArg Subtype.val h),
              Finset.mem_erase.mpr ⟨fun h => hvq (congrArg Subtype.val h), Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun v hv => by
            have hvr' : v ≠ r' := (Finset.mem_erase.mp hv).1
            have hvq' : v ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            exact ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_erase.mpr ⟨fun h => hvr' (Subtype.ext h),
              Finset.mem_erase.mpr ⟨fun h => hvq' (Subtype.ext h), Finset.mem_univ _⟩⟩⟩, rfl⟩)
          (fun v hv => by
            have hva : v ≠ a := (Finset.mem_erase.mp hv).1
            have hvr : v ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            simp only [w, coalNodes, coalNodesReg0_other har w0 q.2 hqr1,
              coalNodesReg0_other har w0 hva hvr, C0_val, map_sub])
    · simp only [w, coalNodes, coalNodesReg0_other har w0 q.2 hqr1, coalNodesReg0_r,
        Subring.coe_add, C0_val, map_add, char2_sub_eq_add]
      change algebraMap K (RatFunc K) (w0 q) + (algebraMap K (RatFunc K) (w0 r') + (eps0 (K := K) : RatFunc K)) =
        (algebraMap K (RatFunc K) (w0 q) + algebraMap K (RatFunc K) (w0 r')) + (eps0 (K := K) : RatFunc K)
      ring
  unfold lagOtherReg0 lagWt
  rw [Subring.coe_mul, invReg0_val, hprod, mul_inv, C0_val, map_inv₀, C0_val]

/-- Uniform `Reg0 K` element for `(coalNodes har w0 q.1 + C0 u) * lagWt (coalNodes har w0) q.1`
for ALL `q : {v : V // v ≠ a}` (both `q = r'` and `q ≠ r'`) with `eval0 = lagWt w0 q`! -/
noncomputable def shiftedLagReg0 {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0)
    (q : {v : V // v ≠ a}) : Reg0 K :=
  if hqr : q = ⟨r, har.symm⟩ then epsLagR har hw0
  else (coalNodesReg0 har w0 q.1 + C0 (w0 ⟨r, har.symm⟩)) * lagOtherReg0 har hw0 q hqr

lemma shiftedLagReg0_val {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0)
    (q : {v : V // v ≠ a}) :
    (shiftedLagReg0 har hw0 q : RatFunc K) =
      (coalNodes har w0 q.1 + C0 (w0 ⟨r, har.symm⟩)) * lagWt (coalNodes har w0) q.1 := by
  unfold shiftedLagReg0
  by_cases hqr : q = ⟨r, har.symm⟩
  · rw [dif_pos hqr, epsLagR_val, hqr]
    simp only [coalNodes, coalNodesReg0_r, Subring.coe_add]
    have hadd : (C0 (w0 ⟨r, har.symm⟩) : RatFunc K) + (eps0 (K := K) : RatFunc K) + (C0 (w0 ⟨r, har.symm⟩) : RatFunc K) =
        (eps0 (K := K) : RatFunc K) := by
      have hcomm : (C0 (w0 ⟨r, har.symm⟩) : RatFunc K) + (eps0 (K := K) : RatFunc K) =
          (eps0 (K := K) : RatFunc K) + (C0 (w0 ⟨r, har.symm⟩) : RatFunc K) := add_comm _ _
      rw [hcomm, add_assoc, char2_add_self, add_zero]
    rw [hadd]
  · rw [dif_neg hqr, Subring.coe_mul, lagOtherReg0_val]; rfl

lemma eval0_shiftedLagReg0 {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0)
    (q : {v : V // v ≠ a}) :
    eval0 (shiftedLagReg0 har hw0 q) = lagWt w0 q := by
  unfold shiftedLagReg0
  by_cases hqr : q = ⟨r, har.symm⟩
  · rw [dif_pos hqr, hqr, eval0_epsLagR]
  · rw [dif_neg hqr, map_mul, map_add, eval0_coalNodesReg0_sub, eval0_C0]
    unfold lagOtherReg0
    rw [map_mul, eval0_C0, eval0_invReg0]
    simp only [map_add, eval0_C0, eval0_eps0, add_zero]
    have hne : w0 q + w0 ⟨r, har.symm⟩ ≠ 0 := by
      rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr fun h => hqr (hw0 h)
    rw [mul_comm (lagWt w0 q), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Uniform `Reg0 K` element for `eps0 * lagWt (coalNodes har w0) v` for ALL `v : V`! -/
noncomputable def epsLagAllReg0 {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0)
    (v : V) : Reg0 K :=
  if hva : v = a then C0 (lagWt w0 ⟨r, har.symm⟩)
  else if hvr : v = r then epsLagR har hw0
  else eps0 * lagOtherReg0 har hw0 ⟨v, hva⟩ (fun h => hvr (congrArg Subtype.val h))

lemma epsLagAllReg0_val {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0) (v : V) :
    (epsLagAllReg0 har hw0 v : RatFunc K) = (eps0 (K := K) : RatFunc K) * lagWt (coalNodes har w0) v := by
  unfold epsLagAllReg0
  by_cases hva : v = a
  · rw [dif_pos hva, hva, epsLagA_val]
  · rw [dif_neg hva]
    by_cases hvr : v = r
    · rw [dif_pos hvr, hvr, epsLagR_val]
    · rw [dif_neg hvr, Subring.coe_mul, lagOtherReg0_val]

lemma eval0_epsLagAllReg0 {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    {a r : V} (har : a ≠ r) {w0 : {v : V // v ≠ a} → K} (hw0 : Function.Injective w0) (v : V) :
    eval0 (epsLagAllReg0 har hw0 v) =
      if v = a ∨ v = r then lagWt w0 ⟨r, har.symm⟩ else 0 := by
  unfold epsLagAllReg0
  by_cases hva : v = a
  · rw [dif_pos hva, eval0_C0, if_pos (Or.inl hva)]
  · rw [dif_neg hva]
    by_cases hvr : v = r
    · rw [dif_pos hvr, eval0_epsLagR, if_pos (Or.inr hvr)]
    · rw [dif_neg hvr, map_mul, eval0_eps0, zero_mul, if_neg (by tauto)]

/-- Helper: splitting a sum over `V` into `a` and `{v : V // v ≠ a}`. -/
lemma sum_split_a {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (a : V) (f : V → M) :
    (∑ v : V, f v) = f a + ∑ v : {v : V // v ≠ a}, f v.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  congr 1
  symm
  refine Finset.sum_bij (fun v _ => v.1)
    (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- **Theorem 1.5(1) + Distinct-Target Extension (`genBordered_coalesce`):**
Coalescing `a → r` (`a ≠ r`) in `genBorderedMat` on `V` (`d ≥ 1`) reduces nonsingularity over `RatFunc K`
to nonsingularity of `genBorderedMat` on `V' = {v : V // v ≠ a}` (`d - 1`, `k + 1` borders)!
(Covers BOTH same-target coalescing [Theorem 1.5(1)] AND distinct-target coalescing [Theorem 1.13]!) -/
theorem genBordered_coalesce {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    (L : Tournament V) {a r : V} (har : a ≠ r)
    {d e₂ k : ℕ} (hd : 1 ≤ d)
    (anchor : Fin k → V) (hanc : ∀ c, anchor c ≠ a)
    (ind : Fin k → V → ZMod 2)
    (delta : Fin k → Fin k → ZMod 2)
    (w0 : {v : V // v ≠ a} → K) (hw0 : Function.Injective w0)
    (hdet0 :
      let V' := {v : V // v ≠ a}
      let r' : V' := ⟨r, har.symm⟩
      let L' := inducedTournament L (fun v => v ≠ a)
      let anchor' : Fin (k + 1) → V' := Fin.cons r' (fun c => ⟨anchor c, hanc c⟩)
      let ind' : Fin (k + 1) → V' → ZMod 2 :=
        Fin.cons (fun q => if q = r' then 0 else L.adj q.1 a + L.adj q.1 r) (fun c q => ind c q.1)
      let delta' : Fin (k + 1) → Fin (k + 1) → ZMod 2 :=
        Fin.cons (Fin.cons 0 (fun c => ind c a + ind c r))
                 (fun c₁ => Fin.cons (ind c₁ a + ind c₁ r) (fun c₂ => delta c₁ c₂))
      (genBorderedMat L' w0 (d - 1) e₂ (k + 1) anchor' ind' delta').det ≠ 0) :
    ∃ w : V → RatFunc K, Function.Injective w ∧
      (genBorderedMat L w d e₂ k anchor ind delta).det ≠ 0 := by
  -- Re-index `d = d' + 1` cleanly!
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let V' := {v : V // v ≠ a}
  let r' : V' := ⟨r, har.symm⟩
  let u : K := w0 r'
  let C : K := lagWt w0 r'
  have hCne : C ≠ 0 := lagWt_ne_zero hw0 r'
  let L' := inducedTournament L (fun v => v ≠ a)
  let anchor' : Fin (k + 1) → V' := Fin.cons r' (fun c => ⟨anchor c, hanc c⟩)
  let ind' : Fin (k + 1) → V' → ZMod 2 :=
    Fin.cons (fun q => if q = r' then 0 else L.adj q.1 a + L.adj q.1 r) (fun c q => ind c q.1)
  let delta' : Fin (k + 1) → Fin (k + 1) → ZMod 2 :=
    Fin.cons (Fin.cons 0 (fun c => ind c a + ind c r))
             (fun c₁ => Fin.cons (ind c₁ a + ind c₁ r) (fun c₂ => delta c₁ c₂))
  let w : V → RatFunc K := coalNodes har w0
  let wR : V → Reg0 K := coalNodesReg0 har w0
  refine ⟨w, coalNodes_injective har hw0, ?_⟩
  let Idx := (Fin (d' + 2) × Fin e₂) ⊕ (Fin k × Fin e₂)
  let Idx' := (Fin (d' + 1) × Fin e₂) ⊕ (Fin (k + 1) × Fin e₂)
  -- Bijection `eIdx : Idx' ≃ Idx`:
  let eIdx : Idx' ≃ Idx :=
    { toFun := fun
        | Sum.inl (i', j) => Sum.inl (i'.succ, j)
        | Sum.inr (c, m) => Fin.cases (Sum.inl (0, m)) (fun c₀ => Sum.inr (c₀, m)) c
      invFun := fun
        | Sum.inl (i, j) => Fin.cases (Sum.inr (0, j)) (fun i' => Sum.inl (i', j)) i
        | Sum.inr (c₀, m) => Sum.inr (c₀.succ, m)
      left_inv := fun
        | Sum.inl (i', j) => by simp
        | Sum.inr (c, m) => by refine Fin.cases ?_ ?_ c <;> simp
      right_inv := fun
        | Sum.inl (i, j) => by refine Fin.cases ?_ ?_ i <;> simp
        | Sum.inr (c₀, m) => by simp }
  let M : Matrix Idx Idx (RatFunc K) := genBorderedMat L w (d' + 1) e₂ k anchor ind delta
  -- Basis-change + scaling matrix `P : Matrix Idx' Idx (RatFunc K)`:
  let P : Matrix Idx' Idx (RatFunc K) := Matrix.of fun x y =>
    match x, y with
    | Sum.inl (i', j), Sum.inl (i, j') =>
        if j' = j then (if i = i'.succ then 1 else if i = i'.castSucc then (C0 u : RatFunc K) else 0) else 0
    | Sum.inr (c, m), Sum.inl (i, j') =>
        if c = 0 ∧ i = 0 ∧ j' = m then (eps0 (K := K) : RatFunc K) else 0
    | Sum.inr (c, m), Sum.inr (c₀, m') =>
        if c = c₀.succ ∧ m' = m then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
  -- Helper: left action `(P * N) x y` in 3 exact cases!
  have hP_mul : ∀ {α : Type} [Fintype α] (N : Matrix Idx α (RatFunc K)) (x : Idx') (y : α),
      (P * N) x y = match x with
        | Sum.inl (i', j) => N (Sum.inl (i'.succ, j)) y + (C0 u : RatFunc K) * N (Sum.inl (i'.castSucc, j)) y
        | Sum.inr (c, m) =>
            Fin.cases ((eps0 (K := K) : RatFunc K) * N (Sum.inl (0, m)) y) (fun c₀ => N (Sum.inr (c₀, m)) y) c := by
    intro α _ N x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases x with
    | inl i'j =>
      rcases i'j with ⟨i', j⟩
      have hs2 : (∑ z : Fin k × Fin e₂, P (Sum.inl (i', j)) (Sum.inr z) * N (Sum.inr z) y) = 0 := by
        refine Finset.sum_eq_zero fun z _ => by simp [P]
      rw [hs2, add_zero]
      have hpair : ∀ z : Fin (d' + 2) × Fin e₂,
          P (Sum.inl (i', j)) (Sum.inl z) * N (Sum.inl z) y =
            (if z = (i'.succ, j) then N (Sum.inl (i'.succ, j)) y else 0) +
            (if z = (i'.castSucc, j) then (C0 u : RatFunc K) * N (Sum.inl (i'.castSucc, j)) y else 0) := fun ⟨i, j'⟩ => by
        simp only [P, Matrix.of_apply, Prod.mk.injEq]
        by_cases hj : j' = j
        · subst hj
          have hne : i'.succ ≠ i'.castSucc := by intro h; have := congrArg Fin.val h; simp at this
          by_cases h1 : i = i'.succ
          · subst h1; simp [hne]
          · by_cases h2 : i = i'.castSucc
            · subst h2; simp [h1]
            · simp [h1, h2]
        · simp [hj]
      simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    | inr cm =>
      rcases cm with ⟨c, m⟩
      refine Fin.cases ?_ (fun c₀ => ?_) c
      · have hs2 : (∑ z : Fin k × Fin e₂, P (Sum.inr (0, m)) (Sum.inr z) * N (Sum.inr z) y) = 0 := by
          refine Finset.sum_eq_zero fun z _ => by simp [P, (Fin.succ_ne_zero z.1).symm]
        rw [hs2, add_zero]
        have hs1 : ∀ z : Fin (d' + 2) × Fin e₂,
            P (Sum.inr (0, m)) (Sum.inl z) * N (Sum.inl z) y =
              if z = (0, m) then (eps0 (K := K) : RatFunc K) * N (Sum.inl (0, m)) y else 0 := fun ⟨i, j'⟩ => by
          simp only [P, Matrix.of_apply, Prod.mk.injEq, true_and]
          split_ifs <;> simp_all
        simp_rw [hs1, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; rfl
      · have hs1 : (∑ z : Fin (d' + 2) × Fin e₂, P (Sum.inr (c₀.succ, m)) (Sum.inl z) * N (Sum.inl z) y) = 0 := by
          refine Finset.sum_eq_zero fun z _ => by simp [P, Fin.succ_ne_zero c₀]
        rw [hs1, zero_add]
        have hs2 : ∀ z : Fin k × Fin e₂,
            P (Sum.inr (c₀.succ, m)) (Sum.inr z) * N (Sum.inr z) y =
              if z = (c₀, m) then N (Sum.inr (c₀, m)) y else 0 := fun ⟨c', m'⟩ => by
          simp only [P, Matrix.of_apply, Prod.mk.injEq, Fin.succ_inj]
          by_cases hc : c₀ = c' <;> by_cases hm : m' = m <;> simp [hc, hm, eq_comm]
        simp_rw [hs2, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; rfl
  -- Helper: right action `(N * Pᵀ) x y` in 3 exact cases!
  have hmul_PT : ∀ {α : Type} [Fintype α] (N : Matrix α Idx (RatFunc K)) (x : α) (y : Idx'),
      (N * Pᵀ) x y = match y with
        | Sum.inl (i', j) => N x (Sum.inl (i'.succ, j)) + (C0 u : RatFunc K) * N x (Sum.inl (i'.castSucc, j))
        | Sum.inr (c, m) =>
            Fin.cases ((eps0 (K := K) : RatFunc K) * N x (Sum.inl (0, m))) (fun c₀ => N x (Sum.inr (c₀, m))) c := by
    intro α _ N x y
    have htr : (N * Pᵀ) x y = (P * Nᵀ) y x := by
      rw [← Matrix.transpose_apply (N * Pᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr, hP_mul]
    cases y with
    | inl i'j => rfl
    | inr cm => rcases cm with ⟨c, m⟩; refine Fin.cases ?_ (fun _ => ?_) c <;> rfl
  -- Now construct the explicit `Reg0 K` matrix `A : Matrix Idx' Idx' (Reg0 K)` representing `P * M * Pᵀ`!
  -- First build each of the 4 blocks of `A` in `Reg0 K`:
  let A_box : Matrix (Fin (d' + 1) × Fin e₂) (Fin (d' + 1) × Fin e₂) (Reg0 K) :=
    Matrix.of fun ij ij' =>
      ∑ p : V', ∑ q : V',
        C0 (tourEntry (K := K) (L.adj p.1 q.1)) *
          shiftedLagReg0 har hw0 p * shiftedLagReg0 har hw0 q *
          (wR p.1 + wR q.1) ^ 3 * wR p.1 ^ (ij.1.1 + ij'.2.1) * wR q.1 ^ (ij.2.1 + ij'.1.1)
  let A_bdr : Matrix (Fin (d' + 1) × Fin e₂) (Fin (k + 1) × Fin e₂) (Reg0 K) :=
    Matrix.of fun ij cm =>
      Fin.cases
        -- New border `c = 0`: `eps0 * B^{(3)}((X + u) X^i Y^j, Y^m)`
        (∑ p : V', ∑ q : V,
          C0 (tourEntry (K := K) (L.adj p.1 q)) *
            shiftedLagReg0 har hw0 p * epsLagAllReg0 har hw0 q *
            (wR p.1 + wR q) ^ 3 * wR p.1 ^ (ij.1.1 + cm.2.1) * wR q ^ ij.2.1)
        -- Existing border `c = c₀.succ`: `borderBlock ((X + u) X^i Y^j, (c₀, m))`
        (fun c₀ =>
          ∑ q : V',
            C0 (tourEntry (K := K) (ind c₀ q.1)) *
              shiftedLagReg0 har hw0 q *
              (wR q.1 + wR (anchor c₀)) ^ 3 * wR q.1 ^ (ij.1.1 + cm.2.1) * wR (anchor c₀) ^ ij.2.1)
        cm.1
  let A_bdrL : Matrix (Fin (k + 1) × Fin e₂) (Fin (d' + 1) × Fin e₂) (Reg0 K) :=
    Matrix.of fun cm ij' =>
      Fin.cases
        -- New border `c = 0`: `eps0 * B^{(3)}(Y^m, (X + u) X^{i'} Y^{j'})`
        (∑ p : V, ∑ q : V',
          C0 (tourEntry (K := K) (L.adj p q.1)) *
            epsLagAllReg0 har hw0 p * shiftedLagReg0 har hw0 q *
            (wR p + wR q.1) ^ 3 * wR p ^ ij'.2.1 * wR q.1 ^ (cm.2.1 + ij'.1.1))
        (fun c₀ =>
          ∑ q : V',
            C0 (tourEntry (K := K) (ind c₀ q.1)) *
              shiftedLagReg0 har hw0 q *
              (wR q.1 + wR (anchor c₀)) ^ 3 * wR q.1 ^ (ij'.1.1 + cm.2.1) * wR (anchor c₀) ^ ij'.2.1)
        cm.1
  let A_cor : Matrix (Fin (k + 1) × Fin e₂) (Fin (k + 1) × Fin e₂) (Reg0 K) :=
    Matrix.of fun cm₁ cm₂ =>
      Fin.cases
        (Fin.cases
          -- `(0, m₁), (0, m₂)`: `eps0^2 * B^{(3)}(Y^{m₁}, Y^{m₂})`
          (∑ p : V, ∑ q : V,
            C0 (tourEntry (K := K) (L.adj p q)) *
              epsLagAllReg0 har hw0 p * epsLagAllReg0 har hw0 q *
              (wR p + wR q) ^ 3 * wR p ^ cm₂.2.1 * wR q ^ cm₁.2.1)
          -- `(0, m₁), (c₂.succ, m₂)`: `eps0 * borderBlock ((0, m₁), (c₂, m₂))`
          (fun c₂ =>
            ∑ q : V,
              C0 (tourEntry (K := K) (ind c₂ q)) *
                epsLagAllReg0 har hw0 q *
                (wR q + wR (anchor c₂)) ^ 3 * wR q ^ cm₂.2.1 * wR (anchor c₂) ^ cm₁.2.1)
          cm₂.1)
        (fun c₁ =>
          Fin.cases
            -- `(c₁.succ, m₁), (0, m₂)`: `eps0 * borderBlock ((0, m₂), (c₁, m₁))`
            (∑ q : V,
              C0 (tourEntry (K := K) (ind c₁ q)) *
                epsLagAllReg0 har hw0 q *
                (wR q + wR (anchor c₁)) ^ 3 * wR q ^ cm₁.2.1 * wR (anchor c₁) ^ cm₂.2.1)
            -- `(c₁.succ, m₁), (c₂.succ, m₂)`: existing `cornerBlock`
            (fun c₂ =>
              C0 (tourEntry (K := K) (delta c₁ c₂)) *
                (wR (anchor c₁) + wR (anchor c₂)) ^ 3 *
                wR (anchor c₂) ^ cm₁.2.1 * wR (anchor c₁) ^ cm₂.2.1)
            cm₂.1)
        cm₁.1
  let A : Matrix Idx' Idx' (Reg0 K) := Matrix.fromBlocks A_box A_bdr A_bdrL A_cor
  -- Verify `P * M * Pᵀ = A.map (Reg0 K).subtype` entry-by-entry!
  have hPMP : P * M * Pᵀ = A.map (Reg0 K).subtype := by
    have hwa_u : w a + (C0 u : RatFunc K) = 0 := by
      simp only [w, coalNodes, coalNodesReg0_a, u]
      exact char2_add_self _
    have hteC : ∀ b : ZMod 2, (C0 (tourEntry (K := K) b) : RatFunc K) = tourEntry (K := RatFunc K) b :=
      fun b => by rw [C0_val, tourEntry_map]
    ext x y
    rw [Matrix.map_apply, Matrix.mul_assoc, hP_mul]
    cases x with
    | inl ij =>
      dsimp only
      rw [hmul_PT, hmul_PT]
      cases y with
      | inl ij' =>
        dsimp only
        simp only [A, Matrix.fromBlocks_apply₁₁, A_box, Matrix.of_apply, map_sum, map_mul, map_add,
          map_pow, Subring.coe_subtype, shiftedLagReg0_val, hteC]
        simp only [M, genBorderedMat, Matrix.fromBlocks_apply₁₁, boxBlock, Matrix.of_apply]
        -- Combine the 4 double sums on LHS into `∑ p : V, ∑ q : V, ... * (w p + C0 u) * (w q + C0 u)`!
        have hcomb : ∀ p q : V,
            (tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
              w p ^ (ij.1.1 + 1 + ij'.2.1) * w q ^ (ij.2.1 + (ij'.1.1 + 1)) +
              (C0 u : RatFunc K) * (tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
                w p ^ (ij.1.1 + 1 + ij'.2.1) * w q ^ (ij.2.1 + ij'.1.1))) +
            (C0 u : RatFunc K) *
              (tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
                w p ^ (ij.1.1 + ij'.2.1) * w q ^ (ij.2.1 + (ij'.1.1 + 1)) +
                (C0 u : RatFunc K) * (tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
                  w p ^ (ij.1.1 + ij'.2.1) * w q ^ (ij.2.1 + ij'.1.1))) =
            tourEntry (K := RatFunc K) (L.adj p q) *
              ((w p + C0 u) * lagWt w p) * ((w q + C0 u) * lagWt w q) *
              (w p + w q) ^ 3 * w p ^ (ij.1.1 + ij'.2.1) * w q ^ (ij.2.1 + ij'.1.1) := by
          intro p q
          have hp1 : ij.1.1 + 1 + ij'.2.1 = (ij.1.1 + ij'.2.1) + 1 := by omega
          have hq1 : ij.2.1 + (ij'.1.1 + 1) = (ij.2.1 + ij'.1.1) + 1 := by omega
          rw [hp1, hq1, pow_succ, pow_succ]; ring
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        have hinner : ∀ p : V,
            (∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
              w p ^ (ij.1.1 + 1 + ij'.2.1) * w q ^ (ij.2.1 + (ij'.1.1 + 1))) +
            (C0 u : RatFunc K) * (∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
              w p ^ (ij.1.1 + 1 + ij'.2.1) * w q ^ (ij.2.1 + ij'.1.1)) +
            ((C0 u : RatFunc K) * (∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
              w p ^ (ij.1.1 + ij'.2.1) * w q ^ (ij.2.1 + (ij'.1.1 + 1))) +
            (C0 u : RatFunc K) * ((C0 u : RatFunc K) * (∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
              w p ^ (ij.1.1 + ij'.2.1) * w q ^ (ij.2.1 + ij'.1.1)))) =
            ∑ q : V, tourEntry (K := RatFunc K) (L.adj p q) *
              ((w p + C0 u) * lagWt w p) * ((w q + C0 u) * lagWt w q) *
              (w p + w q) ^ 3 * w p ^ (ij.1.1 + ij'.2.1) * w q ^ (ij.2.1 + ij'.1.1) := fun p => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ => by simpa only [mul_add] using hcomb p q
        -- Re-associate outer sum and drop `p = a` and `q = a` using `w a + C0 u = 0`!
        calc
          _ = ∑ p : V, ∑ q : V,
                tourEntry (K := RatFunc K) (L.adj p q) *
                  ((w p + C0 u) * lagWt w p) * ((w q + C0 u) * lagWt w q) *
                  (w p + w q) ^ 3 * w p ^ (ij.1.1 + ij'.2.1) * w q ^ (ij.2.1 + ij'.1.1) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            have := hinner p
            simpa only [mul_add, add_assoc] using this
          _ = ∑ p : V', ∑ q : V',
                tourEntry (K := RatFunc K) (L.adj p.1 q.1) *
                  ((w p.1 + C0 u) * lagWt w p.1) * ((w q.1 + C0 u) * lagWt w q.1) *
                  (w p.1 + w q.1) ^ 3 * w p.1 ^ (ij.1.1 + ij'.2.1) * w q.1 ^ (ij.2.1 + ij'.1.1) := by
            rw [sum_split_a a]
            have hp0 : (∑ q : V, tourEntry (K := RatFunc K) (L.adj a q) *
                ((w a + C0 u) * lagWt w a) * ((w q + C0 u) * lagWt w q) *
                (w a + w q) ^ 3 * w a ^ (ij.1.1 + ij'.2.1) * w q ^ (ij.2.1 + ij'.1.1)) = 0 :=
              Finset.sum_eq_zero fun q _ => by rw [hwa_u]; ring
            rw [hp0, zero_add]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [sum_split_a a]
            have hq0 : tourEntry (K := RatFunc K) (L.adj p.1 a) *
                ((w p.1 + C0 u) * lagWt w p.1) * ((w a + C0 u) * lagWt w a) *
                (w p.1 + w a) ^ 3 * w p.1 ^ (ij.1.1 + ij'.2.1) * w a ^ (ij.2.1 + ij'.1.1) = 0 := by
              rw [hwa_u]; ring
            rw [hq0, zero_add]
          _ = _ := rfl
      | inr cm =>
        dsimp only
        rcases cm with ⟨c, m⟩
        refine Fin.cases ?_ (fun c₀ => ?_) c
        · simp only [Fin.cases_zero, A, Matrix.fromBlocks_apply₁₂, A_bdr, Matrix.of_apply,
            map_sum, map_mul, map_add, map_pow, Subring.coe_subtype, shiftedLagReg0_val,
            epsLagAllReg0_val, hteC, M, genBorderedMat, Matrix.fromBlocks_apply₁₁, boxBlock,
            Fin.val_succ, Fin.val_castSucc, Fin.val_zero, add_zero]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          calc
            _ = ∑ p : V, ∑ q : V,
                  tourEntry (K := RatFunc K) (L.adj p q) *
                    ((w p + C0 u) * lagWt w p) * ((eps0 (K := K) : RatFunc K) * lagWt w q) *
                    (w p + w q) ^ 3 * w p ^ (ij.1.1 + m.1) * w q ^ ij.2.1 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => ?_
              have hp1 : ij.1.1 + 1 + m.1 = (ij.1.1 + m.1) + 1 := by omega
              rw [hp1, pow_succ]; ring
            _ = ∑ p : V', ∑ q : V,
                  tourEntry (K := RatFunc K) (L.adj p.1 q) *
                    ((w p.1 + C0 u) * lagWt w p.1) * ((eps0 (K := K) : RatFunc K) * lagWt w q) *
                    (w p.1 + w q) ^ 3 * w p.1 ^ (ij.1.1 + m.1) * w q ^ ij.2.1 := by
              rw [sum_split_a a]
              have hp0 : (∑ q : V, tourEntry (K := RatFunc K) (L.adj a q) *
                  ((w a + C0 u) * lagWt w a) * ((eps0 (K := K) : RatFunc K) * lagWt w q) *
                  (w a + w q) ^ 3 * w a ^ (ij.1.1 + m.1) * w q ^ ij.2.1) = 0 :=
                Finset.sum_eq_zero fun q _ => by rw [hwa_u]; ring
              rw [hp0, zero_add]
            _ = _ := rfl
        · simp only [Fin.cases_succ, A, Matrix.fromBlocks_apply₁₂, A_bdr, Matrix.of_apply,
            map_sum, map_mul, map_add, map_pow, Subring.coe_subtype, shiftedLagReg0_val, hteC,
            M, genBorderedMat, Matrix.fromBlocks_apply₁₂, borderBlock, Fin.val_succ, Fin.val_castSucc]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          calc
            _ = ∑ q : V,
                  tourEntry (K := RatFunc K) (ind c₀ q) *
                    ((w q + C0 u) * lagWt w q) * (w q + w (anchor c₀)) ^ 3 *
                    w q ^ (ij.1.1 + m.1) * w (anchor c₀) ^ ij.2.1 := by
              refine Finset.sum_congr rfl fun q _ => ?_
              have hq1 : ij.1.1 + 1 + m.1 = (ij.1.1 + m.1) + 1 := by omega
              rw [hq1, pow_succ]; ring
            _ = _ := by
              rw [sum_split_a a]
              have hq0 : tourEntry (K := RatFunc K) (ind c₀ a) *
                  ((w a + C0 u) * lagWt w a) * (w a + w (anchor c₀)) ^ 3 *
                  w a ^ (ij.1.1 + m.1) * w (anchor c₀) ^ ij.2.1 = 0 := by
                rw [hwa_u]; ring
              rw [hq0, zero_add]; rfl
    | inr cm =>
      dsimp only
      rcases cm with ⟨c, m⟩
      refine Fin.cases ?_ (fun c₀ => ?_) c
      · rw [Fin.cases_zero, hmul_PT]
        cases y with
        | inl ij' =>
          dsimp only
          simp only [A, Matrix.fromBlocks_apply₂₁, A_bdrL, Matrix.of_apply, Fin.cases_zero,
            map_sum, map_mul, map_add, map_pow, Subring.coe_subtype, shiftedLagReg0_val,
            epsLagAllReg0_val, hteC, M, genBorderedMat, Matrix.fromBlocks_apply₁₁, boxBlock,
            Fin.val_succ, Fin.val_castSucc, Fin.val_zero, zero_add]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          calc
            _ = ∑ q : V,
                  tourEntry (K := RatFunc K) (L.adj p q) *
                    ((eps0 (K := K) : RatFunc K) * lagWt w p) * ((w q + C0 u) * lagWt w q) *
                    (w p + w q) ^ 3 * w p ^ ij'.2.1 * w q ^ (m.1 + ij'.1.1) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              have hq1 : m.1 + (ij'.1.1 + 1) = (m.1 + ij'.1.1) + 1 := by omega
              rw [hq1, pow_succ]; ring
            _ = _ := by
              rw [sum_split_a a]
              have hq0 : tourEntry (K := RatFunc K) (L.adj p a) *
                  ((eps0 (K := K) : RatFunc K) * lagWt w p) * ((w a + C0 u) * lagWt w a) *
                  (w p + w a) ^ 3 * w p ^ ij'.2.1 * w a ^ (m.1 + ij'.1.1) = 0 := by
                rw [hwa_u]; ring
              rw [hq0, zero_add]; rfl
        | inr cm₂ =>
          dsimp only
          rcases cm₂ with ⟨c₂, m₂⟩
          refine Fin.cases ?_ (fun c₂' => ?_) c₂
          · simp only [Fin.cases_zero, A, Matrix.fromBlocks_apply₂₂, A_cor, Matrix.of_apply,
              map_sum, map_mul, map_add, map_pow, Subring.coe_subtype, epsLagAllReg0_val, hteC,
              M, genBorderedMat, Matrix.fromBlocks_apply₁₁, boxBlock, Fin.val_zero, zero_add, add_zero]
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by dsimp only [w, wR, coalNodes]; ring
          · simp only [Fin.cases_succ, Fin.cases_zero, A, Matrix.fromBlocks_apply₂₂, A_cor, Matrix.of_apply,
              map_sum, map_mul, map_add, map_pow, Subring.coe_subtype, epsLagAllReg0_val, hteC,
              M, genBorderedMat, Matrix.fromBlocks_apply₁₂, borderBlock, Fin.val_zero, zero_add]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by dsimp only [w, wR, coalNodes]; ring
      · rw [Fin.cases_succ, hmul_PT]
        cases y with
        | inl ij' =>
          dsimp only
          simp only [A, Matrix.fromBlocks_apply₂₁, A_bdrL, Matrix.of_apply, Fin.cases_succ,
            map_sum, map_mul, map_add, map_pow, Subring.coe_subtype, shiftedLagReg0_val, hteC,
            M, genBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, borderBlock,
            Fin.val_succ, Fin.val_castSucc]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          calc
            _ = ∑ q : V,
                  tourEntry (K := RatFunc K) (ind c₀ q) *
                    ((w q + C0 u) * lagWt w q) * (w q + w (anchor c₀)) ^ 3 *
                    w q ^ (ij'.1.1 + m.1) * w (anchor c₀) ^ ij'.2.1 := by
              refine Finset.sum_congr rfl fun q _ => ?_
              have hq1 : ij'.1.1 + 1 + m.1 = (ij'.1.1 + m.1) + 1 := by omega
              rw [hq1, pow_succ]; ring
            _ = _ := by
              rw [sum_split_a a]
              have hq0 : tourEntry (K := RatFunc K) (ind c₀ a) *
                  ((w a + C0 u) * lagWt w a) * (w a + w (anchor c₀)) ^ 3 *
                  w a ^ (ij'.1.1 + m.1) * w (anchor c₀) ^ ij'.2.1 = 0 := by
                rw [hwa_u]; ring
              rw [hq0, zero_add]; rfl
        | inr cm₂ =>
          dsimp only
          rcases cm₂ with ⟨c₂, m₂⟩
          refine Fin.cases ?_ (fun c₂' => ?_) c₂
          · simp only [Fin.cases_zero, Fin.cases_succ, A, Matrix.fromBlocks_apply₂₂, A_cor, Matrix.of_apply,
              map_sum, map_mul, map_add, map_pow, Subring.coe_subtype, epsLagAllReg0_val, hteC,
              M, genBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, borderBlock,
              Fin.val_zero, zero_add]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by dsimp only [w, wR, coalNodes]; ring
          · simp only [Fin.cases_succ, A, Matrix.fromBlocks_apply₂₂, A_cor, Matrix.of_apply,
              map_mul, map_add, map_pow, Subring.coe_subtype, hteC,
              M, genBorderedMat, Matrix.fromBlocks_apply₂₂, cornerBlock]
            rfl
  -- Now evaluate `A.map eval0` and show `A.map eval0 = D_C * M' * D_C` where `M' = genBorderedMat L' w0 ...`!
  let M' : Matrix Idx' Idx' K := genBorderedMat L' w0 d' e₂ (k + 1) anchor' ind' delta'
  let scaleC : Idx' → K := fun
    | Sum.inl _ => 1
    | Sum.inr (c, _) => if c = 0 then C else 1
  have hA_eval0 : A.map eval0 = Matrix.diagonal scaleC * M' * Matrix.diagonal scaleC := by
    have hdiag_apply : ∀ x y, (Matrix.diagonal scaleC * M' * Matrix.diagonal scaleC) x y =
        scaleC x * M' x y * scaleC y := fun x y => by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
    -- Helper: sum of `f q` over `q : V` with `if q = a ∨ q = r then C else 0` = `C * (f a + f r)`!
    have hsum_ar : ∀ (f : V → K),
        (∑ q : V, f q * (if q = a ∨ q = r then C else 0)) = C * (f a + f r) := fun f => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hr_mem : r ∈ (Finset.univ : Finset V).erase a := Finset.mem_erase.mpr ⟨har.symm, Finset.mem_univ r⟩
      rw [← Finset.add_sum_erase _ _ hr_mem]
      have hrest : (∑ q ∈ ((Finset.univ : Finset V).erase a).erase r,
          f q * (if q = a ∨ q = r then C else 0)) = 0 :=
        Finset.sum_eq_zero fun q hq => by
          have hqr : q ≠ r := (Finset.mem_erase.mp hq).1
          have hqa : q ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
          simp [hqa, hqr]
      rw [hrest, add_zero, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]; ring
    have hev_a : eval0 (wR a) = u := by simp only [wR, coalNodesReg0_a, eval0_C0, u]; rfl
    have hev_r : eval0 (wR r) = u := by simp only [wR, coalNodesReg0_r, map_add, eval0_C0, eval0_eps0, add_zero, u]; rfl
    have hev_sub : ∀ q : V', eval0 (wR q.1) = w0 q := eval0_coalNodesReg0_sub har w0
    ext x y
    rw [Matrix.map_apply, hdiag_apply]
    cases x with
    | inl ij =>
      cases y with
      | inl ij' =>
        simp only [A, M', genBorderedMat, Matrix.fromBlocks_apply₁₁, A_box, boxBlock, Matrix.of_apply,
          map_sum, map_mul, map_add, map_pow, eval0_C0, eval0_shiftedLagReg0, hev_sub, scaleC,
          one_mul, mul_one, L', inducedTournament]
        rfl
      | inr cm =>
        rcases cm with ⟨c, m⟩
        refine Fin.cases ?_ (fun c₀ => ?_) c
        · simp only [A, M', genBorderedMat, Matrix.fromBlocks_apply₁₂, A_bdr, borderBlock, Matrix.of_apply,
            Fin.cases_zero, Fin.cons_zero, map_sum, map_mul, map_add, map_pow, eval0_C0,
            eval0_shiftedLagReg0, eval0_epsLagAllReg0, scaleC, one_mul, ↓reduceIte, anchor', ind', r']
          rw [mul_comm _ C, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hrearr : (∑ q : V, tourEntry (K := K) (L.adj p.1 q) * lagWt w0 p *
              (if q = a ∨ q = r then C else 0) * (eval0 (wR p.1) + eval0 (wR q)) ^ 3 *
              eval0 (wR p.1) ^ (ij.1.1 + m.1) * eval0 (wR q) ^ ij.2.1) =
              ∑ q : V, (tourEntry (K := K) (L.adj p.1 q) * lagWt w0 p *
                (eval0 (wR p.1) + eval0 (wR q)) ^ 3 * eval0 (wR p.1) ^ (ij.1.1 + m.1) * eval0 (wR q) ^ ij.2.1) *
                (if q = a ∨ q = r then C else 0) :=
            Finset.sum_congr rfl fun q _ => by ring
          rw [hrearr, hsum_ar, hev_a, hev_r, hev_sub]
          by_cases hpr : p = r'
          · subst hpr
            have h0 : w0 r' + u = 0 := char2_add_self u
            rw [if_pos rfl, h0, zero_pow (by norm_num : 3 ≠ 0), tourEntry_zero]; ring
          · rw [if_neg hpr, tourEntry_add]
            change C * _ = C * _
            ring
        · simp only [A, M', genBorderedMat, Matrix.fromBlocks_apply₁₂, A_bdr, borderBlock, Matrix.of_apply,
            Fin.cases_succ, Fin.cons_succ, map_sum, map_mul, map_add, map_pow, eval0_C0,
            eval0_shiftedLagReg0, hev_sub, scaleC, Fin.succ_ne_zero, ↓reduceIte, one_mul, mul_one,
            anchor', ind']
          refine Finset.sum_congr rfl fun q _ => ?_
          have hanc_ev : eval0 (wR (anchor c₀)) = w0 ⟨anchor c₀, hanc c₀⟩ :=
            hev_sub ⟨anchor c₀, hanc c₀⟩
          rw [hanc_ev]
    | inr cm =>
      rcases cm with ⟨c, m⟩
      refine Fin.cases ?_ (fun c₀ => ?_) c
      · cases y with
        | inl ij' =>
          simp only [A, M', genBorderedMat, Matrix.fromBlocks_apply₂₁, A_bdrL, Matrix.transpose_apply,
            borderBlock, Matrix.of_apply, Fin.cases_zero, Fin.cons_zero, map_sum, map_mul, map_add,
            map_pow, eval0_C0, eval0_shiftedLagReg0, eval0_epsLagAllReg0, scaleC, ↓reduceIte, mul_one,
            anchor', ind', r']
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hrearr : (∑ p : V, tourEntry (K := K) (L.adj p q.1) *
              (if p = a ∨ p = r then C else 0) * lagWt w0 q * (eval0 (wR p) + eval0 (wR q.1)) ^ 3 *
              eval0 (wR p) ^ ij'.2.1 * eval0 (wR q.1) ^ (m.1 + ij'.1.1)) =
              ∑ p : V, (tourEntry (K := K) (L.adj p q.1) * lagWt w0 q *
                (eval0 (wR p) + eval0 (wR q.1)) ^ 3 * eval0 (wR p) ^ ij'.2.1 * eval0 (wR q.1) ^ (m.1 + ij'.1.1)) *
                (if p = a ∨ p = r then C else 0) :=
            Finset.sum_congr rfl fun p _ => by ring
          rw [hrearr, hsum_ar, hev_a, hev_r, hev_sub]
          by_cases hqr : q = r'
          · subst hqr
            have h0 : u + w0 r' = 0 := char2_add_self u
            rw [if_pos rfl, h0, zero_pow (by norm_num : 3 ≠ 0), tourEntry_zero]; ring
          · rw [if_neg hqr]
            -- Since `q ≠ a` and `q ≠ r`, `L.adj a q.1 + L.adj r q.1 = L.adj q.1 a + L.adj q.1 r` in `ZMod 2`!
            have hq_ne_r : q.1 ≠ r := fun h => hqr (Subtype.ext h)
            have hswap : L.adj a q.1 + L.adj r q.1 = L.adj q.1 a + L.adj q.1 r := by
              have h1 := L.complete q.1 a q.2
              have h2 := L.complete q.1 r hq_ne_r
              have h1' : L.adj a q.1 = 1 + L.adj q.1 a := by
                have := congrArg (· + L.adj q.1 a) h1
                rw [add_comm (L.adj q.1 a) (L.adj a q.1), add_assoc, char2_add_self, add_zero] at this
                simpa [add_comm] using this
              have h2' : L.adj r q.1 = 1 + L.adj q.1 r := by
                have := congrArg (· + L.adj q.1 r) h2
                rw [add_comm (L.adj q.1 r) (L.adj r q.1), add_assoc, char2_add_self, add_zero] at this
                simpa [add_comm] using this
              rw [h1', h2']
              calc (1 + L.adj q.1 a) + (1 + L.adj q.1 r) = (1 + 1) + (L.adj q.1 a + L.adj q.1 r) := by ring
                _ = L.adj q.1 a + L.adj q.1 r := by rw [char2_add_self, zero_add]
            have hte_eq : tourEntry (K := K) (L.adj a q.1) + tourEntry (K := K) (L.adj r q.1) =
                tourEntry (K := K) (L.adj q.1 a + L.adj q.1 r) := by
              rw [← tourEntry_add, hswap]
            calc
              C * (tourEntry (K := K) (L.adj a q.1) * lagWt w0 q * (u + w0 q) ^ 3 * u ^ ij'.2.1 * w0 q ^ (m.1 + ij'.1.1) +
                   tourEntry (K := K) (L.adj r q.1) * lagWt w0 q * (u + w0 q) ^ 3 * u ^ ij'.2.1 * w0 q ^ (m.1 + ij'.1.1))
                = C * ((tourEntry (K := K) (L.adj a q.1) + tourEntry (K := K) (L.adj r q.1)) *
                    lagWt w0 q * (w0 q + u) ^ 3 * w0 q ^ (ij'.1.1 + m.1) * u ^ ij'.2.1) := by
                  rw [add_comm m.1 ij'.1.1]; ring
              _ = _ := by rw [hte_eq]
        | inr cm₂ =>
          rcases cm₂ with ⟨c₂, m₂⟩
          refine Fin.cases ?_ (fun c₂' => ?_) c₂
          · -- `(0, m), (0, m₂)`: `0 = C * 0 * C`!
            simp only [A, M', genBorderedMat, Matrix.fromBlocks_apply₂₂, A_cor, cornerBlock,
              Matrix.of_apply, Fin.cases_zero, Fin.cons_zero, map_sum, map_mul, map_add, map_pow,
              eval0_C0, eval0_epsLagAllReg0, scaleC, ↓reduceIte, delta', tourEntry_zero,
              zero_mul, mul_zero]
            refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
            by_cases hp : p = a ∨ p = r
            · by_cases hq : q = a ∨ q = r
              · have hp_ev : eval0 (wR p) = u := by rcases hp with rfl | rfl <;> assumption
                have hq_ev : eval0 (wR q) = u := by rcases hq with rfl | rfl <;> assumption
                rw [hp_ev, hq_ev, char2_add_self, zero_pow (by norm_num : 3 ≠ 0)]; ring
              · rw [if_neg hq]; ring
            · rw [if_neg hp]; ring
          · -- `(0, m), (c₂'.succ, m₂)`: `C * delta'(0, c₂'.succ) * (u + w_{r₂})^3 * w_{r₂}^m * u^{m₂}`!
            simp only [A, M', genBorderedMat, Matrix.fromBlocks_apply₂₂, A_cor, cornerBlock,
              Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
              map_sum, map_mul, map_add, map_pow, eval0_C0, eval0_epsLagAllReg0, scaleC,
              ↓reduceIte, Fin.succ_ne_zero, mul_one, anchor', delta', r']
            have hrearr : (∑ q : V, tourEntry (K := K) (ind c₂' q) *
                (if q = a ∨ q = r then C else 0) * (eval0 (wR q) + eval0 (wR (anchor c₂'))) ^ 3 *
                eval0 (wR q) ^ m₂.1 * eval0 (wR (anchor c₂')) ^ m.1) =
                ∑ q : V, (tourEntry (K := K) (ind c₂' q) * (eval0 (wR q) + eval0 (wR (anchor c₂'))) ^ 3 *
                  eval0 (wR q) ^ m₂.1 * eval0 (wR (anchor c₂')) ^ m.1) * (if q = a ∨ q = r then C else 0) :=
              Finset.sum_congr rfl fun q _ => by ring
            rw [hrearr, hsum_ar, hev_a, hev_r, hev_sub ⟨anchor c₂', hanc c₂'⟩, tourEntry_add]
            change C * _ = C * _
            ring
      · cases y with
        | inl ij' =>
          simp only [A, M', genBorderedMat, Matrix.fromBlocks_apply₂₁, A_bdrL, Matrix.transpose_apply,
            borderBlock, Matrix.of_apply, Fin.cases_succ, Fin.cons_succ, map_sum, map_mul, map_add,
            map_pow, eval0_C0, eval0_shiftedLagReg0, hev_sub, scaleC, Fin.succ_ne_zero, ↓reduceIte,
            one_mul, mul_one, anchor', ind']
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hev_sub ⟨anchor c₀, hanc c₀⟩]
        | inr cm₂ =>
          rcases cm₂ with ⟨c₂, m₂⟩
          refine Fin.cases ?_ (fun c₂' => ?_) c₂
          · -- `(c₀.succ, m), (0, m₂)`
            simp only [A, M', genBorderedMat, Matrix.fromBlocks_apply₂₂, A_cor, cornerBlock,
              Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
              map_sum, map_mul, map_add, map_pow, eval0_C0, eval0_epsLagAllReg0, scaleC,
              ↓reduceIte, Fin.succ_ne_zero, one_mul, anchor', delta', r']
            have hrearr : (∑ q : V, tourEntry (K := K) (ind c₀ q) *
                (if q = a ∨ q = r then C else 0) * (eval0 (wR q) + eval0 (wR (anchor c₀))) ^ 3 *
                eval0 (wR q) ^ m.1 * eval0 (wR (anchor c₀)) ^ m₂.1) =
                ∑ q : V, (tourEntry (K := K) (ind c₀ q) * (eval0 (wR q) + eval0 (wR (anchor c₀))) ^ 3 *
                  eval0 (wR q) ^ m.1 * eval0 (wR (anchor c₀)) ^ m₂.1) * (if q = a ∨ q = r then C else 0) :=
              Finset.sum_congr rfl fun q _ => by ring
            rw [hrearr, hsum_ar, hev_a, hev_r, hev_sub ⟨anchor c₀, hanc c₀⟩, tourEntry_add,
              add_comm u (w0 ⟨anchor c₀, hanc c₀⟩)]
            change C * _ = _ * C
            ring
          · -- `(c₀.succ, m), (c₂'.succ, m₂)`
            simp only [A, M', genBorderedMat, Matrix.fromBlocks_apply₂₂, A_cor, cornerBlock,
              Matrix.of_apply, Fin.cases_succ, Fin.cons_succ, map_mul, map_add, map_pow, eval0_C0,
              scaleC, Fin.succ_ne_zero, ↓reduceIte, one_mul, mul_one, anchor', delta']
            rw [hev_sub ⟨anchor c₀, hanc c₀⟩, hev_sub ⟨anchor c₂', hanc c₂'⟩]
  -- Conclude `M.det ≠ 0` via `det_ne_zero_of_scaled_reg0` on `M.reindex eIdx.symm eIdx.symm`!
  have hA_det0 : (A.map eval0).det ≠ 0 := by
    rw [hA_eval0, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hdiag_ne : (∏ x : Idx', scaleC x) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
      cases x with
      | inl _ => exact one_ne_zero
      | inr cm => dsimp only [scaleC]; split_ifs; exact hCne; exact one_ne_zero
    exact mul_ne_zero (mul_ne_zero hdiag_ne hdet0) hdiag_ne
  let M_reidx : Matrix Idx' Idx' (RatFunc K) := M.reindex eIdx.symm eIdx.symm
  let U : Matrix Idx' Idx' (RatFunc K) := P.submatrix id eIdx
  have hUMU : U * M_reidx * Uᵀ = A.map (Reg0 K).subtype := by
    rw [← hPMP]
    ext x y
    simp only [Matrix.mul_apply, U, M_reidx, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, id_eq]
    rw [← Equiv.sum_comp eIdx]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [← Equiv.sum_comp eIdx]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  have hM_reidx_ne : M_reidx.det ≠ 0 := det_ne_zero_of_scaled_reg0 M_reidx U Uᵀ A hUMU hA_det0
  rwa [Matrix.det_reindex_self] at hM_reidx_ne

/-! #### Theorem 1.5(2) (Exact Same-Vertex Reduction) & Theorem 1.5(3) (Top `w_r`-Coefficient `Hmat`) -/

/-- The `(s * e₂) × (s * e₂)` border block `L_S^{(s, e₂)}` on `V` anchored at `r : V`. -/
noncomputable def LSmat {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (w : V → K) (r : V) {s : ℕ} (e₂ : ℕ) (ind : Fin s → V → ZMod 2) :
    Matrix (Fin (s * e₂)) (Fin s × Fin e₂) K :=
  Matrix.of fun i cm =>
    ∑ q : V, tourEntry (K := K) (ind cm.1 q) * lagWt w q * (w q + w r) ^ 3 * w q ^ (i.1 + cm.2.1)

/-- The `(s * e₂) × (s * e₂)` moment matrix `H^{(s, e₂)}(E)` on `R`. -/
noncomputable def Hmat {R K : Type*} [Fintype R] [DecidableEq R] [Field K]
    (w : R → K) {s : ℕ} (e₂ : ℕ) (E : Fin s → R → ZMod 2) :
    Matrix (Fin (s * e₂)) (Fin s × Fin e₂) K :=
  Matrix.of fun i cm =>
    ∑ q : R, tourEntry (K := K) (E cm.1 q) * lagWt w q * w q ^ (i.1 + cm.2.1)

/-- Square version of `LSmat` / `Hmat` via `finProdFinEquiv : Fin s × Fin e₂ ≃ Fin (s * e₂)`. -/
noncomputable def LSmatSq {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (w : V → K) (r : V) {s : ℕ} (e₂ : ℕ) (ind : Fin s → V → ZMod 2) :
    Matrix (Fin (s * e₂)) (Fin (s * e₂)) K :=
  (LSmat w r e₂ ind).reindex (Equiv.refl _) finProdFinEquiv

noncomputable def HmatSq {R K : Type*} [Fintype R] [DecidableEq R] [Field K]
    (w : R → K) {s : ℕ} (e₂ : ℕ) (E : Fin s → R → ZMod 2) :
    Matrix (Fin (s * e₂)) (Fin (s * e₂)) K :=
  (Hmat w e₂ E).reindex (Equiv.refl _) finProdFinEquiv

/-- **Theorem 1.5(2) (`same_vertex_reduction`):**
On `V` with distinguished vertex `r : V` (`R := {v : V // v ≠ r}`), `e₂ = e₂' + 1`, `s ≥ 1`, `d + 1 = s * (e₂' + 1)`,
and `s` borders all anchored at `r` with `delta = 0`:
- Splitting `P_{d, e₂'} = K[X]_{≤ d} ⊕ (Y + w r) P_{d, e₂' - 1}` yields the EXACT identity:
  `(genBorderedMat L w d (e₂' + 1) s (fun _ => r) ind 0).det = (LSmatSq w r (e₂' + 1) ind).det ^ 2 * (boxBlock L|_R w|_R d e₂').det`!
  (When `e₂' = 0` [i.e. `e₂ = 1`], `boxBlock` on `Fin 0` has `det = 1`, giving `(LSmatSq w r 1 ind).det ^ 2` directly!) -/
theorem same_vertex_reduction {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    (L : Tournament V) (w : V → K) (hw : Function.Injective w) (r : V)
    {s e₂' d : ℕ} (hd : d + 1 = s * (e₂' + 1))
    (ind : Fin s → V → ZMod 2) :
    (genBorderedMat L w d (e₂' + 1) s (fun _ => r) ind (fun _ _ => 0)).det =
      (LSmatSq w r (e₂' + 1) ind).det ^ 2 *
        (boxBlock (inducedTournament L (fun v => v ≠ r)) (fun q : {v : V // v ≠ r} => w q.1) d e₂').det := by
  let R := {v : V // v ≠ r}
  let L_R := inducedTournament L (fun v => v ≠ r)
  let wR : R → K := fun q => w q.1
  -- Key Lagrange identity on `V = R ∪ {r}`: `(w q.1 + w r) * lagWt w q.1 = lagWt wR q`!
  have hlagR : ∀ q : R, (w q.1 + w r) * lagWt w q.1 = lagWt wR q := fun q => by
    unfold lagWt
    have hr_mem : r ∈ (Finset.univ : Finset V).erase q.1 := Finset.mem_erase.mpr ⟨q.2.symm, Finset.mem_univ r⟩
    rw [← Finset.mul_prod_erase _ _ hr_mem, mul_inv, char2_sub_eq_add, ← mul_assoc,
      mul_inv_cancel₀ (by rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr fun h => q.2 (hw h)), one_mul]
    congr 1
    refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
      (fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun v hv => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
      (fun _ _ => rfl)
  -- Re-index `Fin (d + 1) ≃ Fin (s * (e₂' + 1))`:
  let eD : Fin (d + 1) ≃ Fin (s * (e₂' + 1)) := finCongr hd
  -- Split `Idx := (Fin (d + 1) × Fin (e₂' + 1)) ⊕ (Fin s × Fin (e₂' + 1))`
  -- into `SplitIdx := (Fin s × Fin (e₂' + 1)) ⊕ ((Fin (d + 1) × Fin e₂') ⊕ Fin (d + 1))`
  -- (Order: `(border, (Y + w r) box, X-only box)` for rows, and `(X-only box, (Y + w r) box, border)` for cols!)
  -- WAIT: for `(Q * M * Qᵀ)` with `Q` square on `Idx`, let's first apply basis change `Q` on `Idx` (`det Q = 1`),
  -- where `Q` sends `(i, j'.succ) ↦ X^i Y^{j'+1} + w r * X^i Y^{j'}` and leaves `(i, 0)` and borders unchanged!
  let Idx := (Fin (d + 1) × Fin (e₂' + 1)) ⊕ (Fin s × Fin (e₂' + 1))
  let M : Matrix Idx Idx K := genBorderedMat L w d (e₂' + 1) s (fun _ => r) ind (fun _ _ => 0)
  -- Define `Q_box` on `Fin (d + 1) × Fin (e₂' + 1)`: lower-triangular with `1` on diagonal (`det Q_box = 1`)!
  let Q_box : Matrix (Fin (d + 1) × Fin (e₂' + 1)) (Fin (d + 1) × Fin (e₂' + 1)) K :=
    Matrix.of fun ij ij' =>
      if ij'.1 = ij.1 then
        if ij'.2 = ij.2 then 1
        else if ij'.2.1 + 1 = ij.2.1 then w r
        else 0
      else 0
  have hQ_box_det : Q_box.det = 1 := by
    -- Reindex via `finProdFinEquiv` (lex order): `Q_sqᵀ` is upper-triangular (`y < x → Q_sqᵀ x y = Q_sq y x = 0`)!
    let Q_sq := Q_box.reindex finProdFinEquiv finProdFinEquiv
    have htri : Q_sqᵀ.BlockTriangular id := by
      intro x y hlt
      simp only [Matrix.transpose_apply, Q_sq, Matrix.reindex_apply, Matrix.submatrix_apply,
        Q_box, Matrix.of_apply]
      have hlt_val : y.1 < x.1 := hlt
      have hxy_eq : ∀ z : Fin ((d + 1) * (e₂' + 1)),
          (finProdFinEquiv.symm z).1.1 * (e₂' + 1) + (finProdFinEquiv.symm z).2.1 = z.1 := fun z => by
        change (z.1 / (e₂' + 1)) * (e₂' + 1) + z.1 % (e₂' + 1) = z.1
        rw [mul_comm, Nat.div_add_mod]
      have hx := hxy_eq x
      have hy := hxy_eq y
      split_ifs with h1 h2 h3
      · exfalso; rw [h1, h2] at hx; omega
      · exfalso; rw [h1] at hx; omega
      · rfl
      · rfl
    have hdet_sq : Q_sq.det = 1 := by
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
      refine Finset.prod_eq_one fun x _ => ?_
      simp [Q_sq, Q_box]
    rwa [Matrix.det_reindex_self] at hdet_sq
  let Q : Matrix Idx Idx K := Matrix.fromBlocks Q_box 0 0 1
  have hQ_det : Q.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, hQ_box_det, Matrix.det_one, mul_one]
  -- Compute `M2 := Q * M * Qᵀ` (same determinant as `M` since `Q.det = 1`!):
  let M2 : Matrix Idx Idx K := Q * M * Qᵀ
  have hM2_det : M2.det = M.det := by
    simp [M2, Matrix.det_mul, Matrix.det_transpose, hQ_det]
  -- Helper for `Q_box` acting on rows/cols:
  have hQ_box_mul : ∀ {α : Type} [Fintype α] (N : Matrix (Fin (d + 1) × Fin (e₂' + 1)) α K)
      (i : Fin (d + 1)) (j : Fin (e₂' + 1)) (y : α),
      (Q_box * N) (i, j) y =
        Fin.cases (N (i, 0) y) (fun j' => N (i, j'.succ) y + w r * N (i, j'.castSucc) y) j := by
    intro α _ N i j y
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Finset.sum_eq_single (i, 0)]
      · simp [Q_box]
      · intro z _ hne
        simp only [Q_box, Matrix.of_apply]
        by_cases h1 : z.1 = i
        · by_cases h2 : z.2 = 0
          · exact absurd (Prod.ext h1 h2) hne
          · simp [h1, h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hpair : ∀ z : Fin (d + 1) × Fin (e₂' + 1),
          Q_box (i, j'.succ) z * N z y =
            (if z = (i, j'.succ) then N (i, j'.succ) y else 0) +
            (if z = (i, j'.castSucc) then w r * N (i, j'.castSucc) y else 0) := fun ⟨i', j''⟩ => by
        simp only [Q_box, Matrix.of_apply, Prod.mk.injEq, Fin.val_succ]
        by_cases h1 : i' = i
        · subst h1
          have hne : j'.succ ≠ j'.castSucc := by intro h; have := congrArg Fin.val h; simp at this
          by_cases h2 : j'' = j'.succ
          · subst h2; simp [hne]
          · by_cases h3 : j'' = j'.castSucc
            · subst h3; simp [h2]
            · have h3' : j''.1 ≠ j'.1 := fun h => h3 (Fin.ext h)
              simp [h2, h3, h3']
        · simp [h1]
      simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; rfl
  have hdet_submatrix_char2 : ∀ {α : Type} [Fintype α] [DecidableEq α] (e₁ e₂ : α ≃ Idx),
      (M2.submatrix e₁ e₂).det = M2.det := by
    intro α _ _ e₁ e₂
    have hcomp : M2.submatrix e₁ e₂ = (M2.submatrix (e₂.symm.trans e₁) id).reindex e₂.symm e₂.symm := by
      ext x y; simp
    rw [hcomp, Matrix.det_reindex_self]
    have hperm : (M2.submatrix (e₂.symm.trans e₁) id).det =
        ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : K) * M2.det := Matrix.det_permute _ M2
    rw [hperm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (e₂.symm.trans e₁)) with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]; simp [char2_neg_eq]
  let TriIdx := Fin (s * (e₂' + 1)) ⊕ ((Fin (d + 1) × Fin e₂') ⊕ Fin (s * (e₂' + 1)))
  let eRow : TriIdx ≃ Idx :=
    { toFun := fun
        | Sum.inl k => Sum.inr (finProdFinEquiv.symm k)
        | Sum.inr (Sum.inl (i, j')) => Sum.inl (i, j'.succ)
        | Sum.inr (Sum.inr k) => Sum.inl (eD.symm k, 0)
      invFun := fun
        | Sum.inr cm => Sum.inl (finProdFinEquiv cm)
        | Sum.inl (i, j) => Fin.cases (Sum.inr (Sum.inr (eD i))) (fun j' => Sum.inr (Sum.inl (i, j'))) j
      left_inv := fun
        | Sum.inl k => by change Sum.inl (finProdFinEquiv (finProdFinEquiv.symm k)) = Sum.inl k; rw [finProdFinEquiv.apply_symm_apply]
        | Sum.inr (Sum.inl (i, j')) => by simp
        | Sum.inr (Sum.inr k) => by simp
      right_inv := fun
        | Sum.inr cm => by simp
        | Sum.inl (i, j) => by refine Fin.cases ?_ ?_ j <;> simp }
  let eCol : TriIdx ≃ Idx :=
    { toFun := fun
        | Sum.inl k => Sum.inl (eD.symm k, 0)
        | Sum.inr (Sum.inl (i, j')) => Sum.inl (i, j'.succ)
        | Sum.inr (Sum.inr k) => Sum.inr (finProdFinEquiv.symm k)
      invFun := fun
        | Sum.inl (i, j) => Fin.cases (Sum.inl (eD i)) (fun j' => Sum.inr (Sum.inl (i, j'))) j
        | Sum.inr cm => Sum.inr (Sum.inr (finProdFinEquiv cm))
      left_inv := fun
        | Sum.inl k => by simp
        | Sum.inr (Sum.inl (i, j')) => by simp
        | Sum.inr (Sum.inr k) => by change Sum.inr (Sum.inr (finProdFinEquiv (finProdFinEquiv.symm k))) = _; rw [finProdFinEquiv.apply_symm_apply]
      right_inv := fun
        | Sum.inl (i, j) => by refine Fin.cases ?_ ?_ j <;> simp
        | Sum.inr cm => by simp }
  -- Express `M2 = Q * M * Qᵀ` in explicit `fromBlocks` form once!
  have hM2_blocks : M2 = Matrix.fromBlocks
      (Q_box * boxBlock L w d (e₂' + 1) * Q_boxᵀ)
      (Q_box * borderBlock w d (e₂' + 1) s (fun _ => r) ind)
      ((borderBlock w d (e₂' + 1) s (fun _ => r) ind)ᵀ * Q_boxᵀ)
      (cornerBlock w (e₂' + 1) s (fun _ => r) (fun _ _ => 0)) := by
    change Matrix.fromBlocks Q_box 0 0 1 *
        Matrix.fromBlocks (boxBlock L w d (e₂' + 1)) (borderBlock w d (e₂' + 1) s (fun _ => r) ind)
          (borderBlock w d (e₂' + 1) s (fun _ => r) ind)ᵀ (cornerBlock w (e₂' + 1) s (fun _ => r) (fun _ _ => 0)) *
        (Matrix.fromBlocks Q_box 0 0 1)ᵀ = _
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.transpose_one, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
  let M3 : Matrix TriIdx TriIdx K := M2.submatrix eRow eCol
  have hM3_12 : ∀ a b, M3 (Sum.inl a) (Sum.inr b) = 0 := by
    intro a b
    simp only [M3, Matrix.submatrix_apply, eRow, eCol, Equiv.coe_fn_mk, hM2_blocks]
    cases b with
    | inl ij' =>
      rcases ij' with ⟨i, j'⟩
      rw [Matrix.fromBlocks_apply₂₁]
      have htr : ((borderBlock w d (e₂' + 1) s (fun _ => r) ind)ᵀ * Q_boxᵀ) (finProdFinEquiv.symm a) (i, j'.succ) =
          (Q_box * borderBlock w d (e₂' + 1) s (fun _ => r) ind) (i, j'.succ) (finProdFinEquiv.symm a) := by
        have := congrArg (fun X => X (finProdFinEquiv.symm a) (i, j'.succ))
          (Matrix.transpose_mul Q_box (borderBlock w d (e₂' + 1) s (fun _ => r) ind))
        exact this.symm
      rw [htr, hQ_box_mul (borderBlock w d (e₂' + 1) s (fun _ => r) ind), Fin.cases_succ]
      simp only [borderBlock, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun q _ => ?_
      calc
        _ = (tourEntry (K := K) (ind (finProdFinEquiv.symm a).1 q) * lagWt w q * (w q + w r) ^ 3 *
              w q ^ (i.1 + (finProdFinEquiv.symm a).2.1) * w r ^ j'.1) * (w r + w r) := by
          rw [pow_succ]; ring
        _ = 0 := by rw [char2_add_self, mul_zero]
    | inr k' =>
      rw [Matrix.fromBlocks_apply₂₂]
      simp only [cornerBlock, Matrix.of_apply, tourEntry_zero, zero_mul]
  have hM3_23 : ∀ ij' k', M3 (Sum.inr (Sum.inl ij')) (Sum.inr (Sum.inr k')) = 0 := by
    intro ⟨i, j'⟩ k'
    simp only [M3, Matrix.submatrix_apply, eRow, eCol, Equiv.coe_fn_mk, hM2_blocks]
    rw [Matrix.fromBlocks_apply₁₂, hQ_box_mul (borderBlock w d (e₂' + 1) s (fun _ => r) ind), Fin.cases_succ]
    simp only [borderBlock, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ => ?_
    calc
      _ = (tourEntry (K := K) (ind (finProdFinEquiv.symm k').1 q) * lagWt w q * (w q + w r) ^ 3 *
            w q ^ (i.1 + (finProdFinEquiv.symm k').2.1) * w r ^ j'.1) * (w r + w r) := by
        rw [pow_succ]; ring
      _ = 0 := by rw [char2_add_self, mul_zero]
  have hM3_11 : ∀ a b, M3 (Sum.inl a) (Sum.inl b) = (LSmatSq w r (e₂' + 1) ind)ᵀ a b := by
    intro a b
    simp only [M3, Matrix.submatrix_apply, eRow, eCol, Equiv.coe_fn_mk, hM2_blocks]
    rw [Matrix.fromBlocks_apply₂₁]
    have htr : ((borderBlock w d (e₂' + 1) s (fun _ => r) ind)ᵀ * Q_boxᵀ) (finProdFinEquiv.symm a) (eD.symm b, 0) =
        (Q_box * borderBlock w d (e₂' + 1) s (fun _ => r) ind) (eD.symm b, 0) (finProdFinEquiv.symm a) := by
      have := congrArg (fun X => X (finProdFinEquiv.symm a) (eD.symm b, 0))
        (Matrix.transpose_mul Q_box (borderBlock w d (e₂' + 1) s (fun _ => r) ind))
      exact this.symm
    rw [htr, hQ_box_mul (borderBlock w d (e₂' + 1) s (fun _ => r) ind), Fin.cases_zero]
    have hb : (eD.symm b).1 = b.1 := rfl
    simp only [borderBlock, LSmatSq, LSmat, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply,
      Fin.val_zero, pow_zero, mul_one, hb]
  have hM3_33 : ∀ a b, M3 (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) = LSmatSq w r (e₂' + 1) ind a b := by
    intro a b
    simp only [M3, Matrix.submatrix_apply, eRow, eCol, Equiv.coe_fn_mk, hM2_blocks]
    rw [Matrix.fromBlocks_apply₁₂, hQ_box_mul (borderBlock w d (e₂' + 1) s (fun _ => r) ind), Fin.cases_zero]
    have ha : (eD.symm a).1 = a.1 := rfl
    simp only [borderBlock, LSmatSq, LSmat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply, Fin.val_zero, pow_zero, mul_one, ha]
  have hM3_22 : ∀ ij₁ ij₂, M3 (Sum.inr (Sum.inl ij₁)) (Sum.inr (Sum.inl ij₂)) = boxBlock L_R wR d e₂' ij₁ ij₂ := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [M3, Matrix.submatrix_apply, eRow, eCol, Equiv.coe_fn_mk, hM2_blocks]
    rw [Matrix.fromBlocks_apply₁₁, Matrix.mul_assoc, hQ_box_mul (boxBlock L w d (e₂' + 1) * Q_boxᵀ), Fin.cases_succ]
    have hmulT : ∀ z, (boxBlock L w d (e₂' + 1) * Q_boxᵀ) z (i₂, j₂.succ) =
        boxBlock L w d (e₂' + 1) z (i₂, j₂.succ) + w r * boxBlock L w d (e₂' + 1) z (i₂, j₂.castSucc) := fun z => by
      have htr : (boxBlock L w d (e₂' + 1) * Q_boxᵀ) z (i₂, j₂.succ) =
          (Q_box * (boxBlock L w d (e₂' + 1))ᵀ) (i₂, j₂.succ) z := by
        have := congrArg (fun X => X z (i₂, j₂.succ))
          (Matrix.transpose_mul Q_box (boxBlock L w d (e₂' + 1))ᵀ)
        simpa [Matrix.transpose_transpose] using this.symm
      rw [htr, hQ_box_mul (boxBlock L w d (e₂' + 1))ᵀ, Fin.cases_succ]; rfl
    rw [hmulT, hmulT]
    simp only [boxBlock, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcomb : ∀ p q : V,
        (tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
          w p ^ (i₁.1 + (j₂.1 + 1)) * w q ^ (j₁.1 + 1 + i₂.1) +
          w r * (tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
            w p ^ (i₁.1 + j₂.1) * w q ^ (j₁.1 + 1 + i₂.1))) +
        w r * (tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
          w p ^ (i₁.1 + (j₂.1 + 1)) * w q ^ (j₁.1 + i₂.1) +
          w r * (tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 *
            w p ^ (i₁.1 + j₂.1) * w q ^ (j₁.1 + i₂.1))) =
        tourEntry (K := K) (L.adj p q) * ((w p + w r) * lagWt w p) * ((w q + w r) * lagWt w q) *
          (w p + w q) ^ 3 * w p ^ (i₁.1 + j₂.1) * w q ^ (j₁.1 + i₂.1) := fun p q => by
      have hp1 : i₁.1 + (j₂.1 + 1) = (i₁.1 + j₂.1) + 1 := by omega
      have hq1 : j₁.1 + 1 + i₂.1 = (j₁.1 + i₂.1) + 1 := by omega
      rw [hp1, hq1, pow_succ, pow_succ]; ring
    have hwr0 : w r + w r = 0 := char2_add_self (w r)
    calc
      _ = ∑ p : V, ∑ q : V,
            tourEntry (K := K) (L.adj p q) * ((w p + w r) * lagWt w p) * ((w q + w r) * lagWt w q) *
              (w p + w q) ^ 3 * w p ^ (i₁.1 + j₂.1) * w q ^ (j₁.1 + i₂.1) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        simpa only [mul_add, add_assoc] using hcomb p q
      _ = ∑ p : R, ∑ q : R,
            tourEntry (K := K) (L.adj p.1 q.1) * lagWt wR p * lagWt wR q *
              (wR p + wR q) ^ 3 * wR p ^ (i₁.1 + j₂.1) * wR q ^ (j₁.1 + i₂.1) := by
        rw [sum_split_a r]
        have hp0 : (∑ q : V, tourEntry (K := K) (L.adj r q) * ((w r + w r) * lagWt w r) *
            ((w q + w r) * lagWt w q) * (w r + w q) ^ 3 * w r ^ (i₁.1 + j₂.1) * w q ^ (j₁.1 + i₂.1)) = 0 :=
          Finset.sum_eq_zero fun q _ => by rw [hwr0]; ring
        rw [hp0, zero_add]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [sum_split_a r]
        have hq0 : tourEntry (K := K) (L.adj p.1 r) * ((w p.1 + w r) * lagWt w p.1) *
            ((w r + w r) * lagWt w r) * (w p.1 + w r) ^ 3 * w p.1 ^ (i₁.1 + j₂.1) * w r ^ (j₁.1 + i₂.1) = 0 := by
          rw [hwr0]; ring
        rw [hq0, zero_add]
        refine Finset.sum_congr rfl fun q _ => by rw [hlagR p, hlagR q]
  -- Apply `Matrix.det_fromBlocks_zero₁₂` twice to `M3`!
  rw [← hM2_det, ← hdet_submatrix_char2 eRow eCol]
  let B11 : Matrix (Fin (s * (e₂' + 1))) (Fin (s * (e₂' + 1))) K := (LSmatSq w r (e₂' + 1) ind)ᵀ
  let B22 : Matrix ((Fin (d + 1) × Fin e₂') ⊕ Fin (s * (e₂' + 1)))
                   ((Fin (d + 1) × Fin e₂') ⊕ Fin (s * (e₂' + 1))) K :=
    Matrix.fromBlocks (boxBlock L_R wR d e₂') 0
      (Matrix.of fun a b => M3 (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl b))) (LSmatSq w r (e₂' + 1) ind)
  have hM3_eq : M3 = Matrix.fromBlocks B11 0
      (Matrix.of fun a b => M3 (Sum.inr a) (Sum.inl b)) B22 := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hM3_11 a b
      | inr b => exact hM3_12 a b
    | inr a =>
      cases y with
      | inl b => rfl
      | inr b =>
        cases a with
        | inl a₁ =>
          cases b with
          | inl b₁ => exact hM3_22 a₁ b₁
          | inr b₂ => exact hM3_23 a₁ b₂
        | inr a₂ =>
          cases b with
          | inl b₁ => rfl
          | inr b₂ => exact hM3_33 a₂ b₂
  change M3.det = _
  rw [hM3_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
  simp only [B11, Matrix.det_transpose]
  ring

/-- **Theorem 1.5(3) + Same-Vertex Specialization (`same_vertex_wr_infty`):**
On `V` with `r : V` (`R := {v : V // v ≠ r}`), specializing `w r = eps0⁻¹`, `w q = C0 (w0 q)` in `RatFunc K`
yields `eps0^2 • LSmatSq w r ind → HmatSq w0 (fun c q => ind c q.1)` at `ε = 0`, while `boxBlock` on `R` is unchanged!
Hence if `(HmatSq w0 E).det ≠ 0` AND `(boxBlock L_R w0 d e₂').det ≠ 0`, then
`(genBorderedMat L w d (e₂' + 1) s (fun _ => r) ind 0).det ≠ 0` for injective `w : V → RatFunc K`! -/
theorem same_vertex_wr_infty {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    (L : Tournament V) (r : V) {s e₂' d : ℕ} (hd : d + 1 = s * (e₂' + 1))
    (ind : Fin s → V → ZMod 2) (hind : ∀ c, ind c r = 0)
    (w0 : {v : V // v ≠ r} → K) (hw0 : Function.Injective w0)
    (hH : (HmatSq w0 (e₂' + 1) (fun c q => ind c q.1)).det ≠ 0)
    (hB : (boxBlock (inducedTournament L (fun v => v ≠ r)) w0 d e₂').det ≠ 0) :
    ∃ w : V → RatFunc K, Function.Injective w ∧
      (genBorderedMat L w d (e₂' + 1) s (fun _ => r) ind (fun _ _ => 0)).det ≠ 0 := by
  let R := {v : V // v ≠ r}
  let w : V → RatFunc K := fun v => if hv : v = r then (eps0 (K := K) : RatFunc K)⁻¹ else C0 (w0 ⟨v, hv⟩)
  have hw_inj : Function.Injective w := by
    intro x y hxy
    by_cases hxr : x = r <;> by_cases hyr : y = r
    · rw [hxr, hyr]
    · simp only [w, hxr, hyr, ↓reduceDIte] at hxy
      -- `eps0⁻¹ = C0 c` impossible since `eps0 * C0 c = 1` has `eval0 = 0 ≠ 1`!
      have h1 : (eps0 * C0 (w0 ⟨y, hyr⟩) : Reg0 K) = 1 := by
        apply Subtype.ext
        change (eps0 (K := K) : RatFunc K) * C0 (w0 ⟨y, hyr⟩) = 1
        rw [← hxy, mul_inv_cancel₀ eps0_ne_zero]
      have := congrArg eval0 h1; simp at this
    · simp only [w, hxr, hyr, ↓reduceDIte] at hxy
      have h1 : (eps0 * C0 (w0 ⟨x, hxr⟩) : Reg0 K) = 1 := by
        apply Subtype.ext
        change (eps0 (K := K) : RatFunc K) * C0 (w0 ⟨x, hxr⟩) = 1
        rw [hxy, mul_inv_cancel₀ eps0_ne_zero]
      have := congrArg eval0 h1; simp at this
    · simp only [w, hxr, hyr, ↓reduceDIte] at hxy
      have hreg : C0 (w0 ⟨x, hxr⟩) = C0 (w0 ⟨y, hyr⟩) := Subtype.ext hxy
      have hev := congrArg eval0 hreg
      simp only [eval0_C0] at hev
      exact congrArg Subtype.val (hw0 hev)
  refine ⟨w, hw_inj, ?_⟩
  rw [same_vertex_reduction L w hw_inj r hd ind]
  -- 1. Show `(boxBlock L_R (fun q => w q.1) d e₂').det ≠ 0` since `w q.1 = C0 (w0 q)`!
  have hB_rf : (boxBlock (inducedTournament L (fun v => v ≠ r)) (fun q : R => w q.1) d e₂').det ≠ 0 := by
    have hmap : boxBlock (inducedTournament L (fun v => v ≠ r)) (fun q : R => w q.1) d e₂' =
        (boxBlock (inducedTournament L (fun v => v ≠ r)) w0 d e₂').map (algebraMap K (RatFunc K)) := by
      ext ij ij'
      have hlag : ∀ q : R, lagWt (fun q' : R => w q'.1) q = algebraMap K (RatFunc K) (lagWt w0 q) := fun q => by
        unfold lagWt
        rw [map_inv₀, map_prod]
        congr 1; refine Finset.prod_congr rfl fun v _ => by simp [w, q.2, v.2, C0_val]
      simp only [boxBlock, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, map_add, map_pow,
        tourEntry_map, hlag]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
        simp [w, p.2, q.2, C0_val]
    rw [hmap, map_det_eq]
    intro h0
    exact hB ((algebraMap K (RatFunc K)).injective (h0.trans (map_zero _).symm))
  -- 2. Show `(LSmatSq w r (e₂' + 1) ind).det ≠ 0` by `eps0^2 • LSmatSq w r (e₂' + 1) ind ∈ Reg0 K` with `eval0 = HmatSq w0 (e₂' + 1) E`!
  have hLS_ne : (LSmatSq w r (e₂' + 1) ind).det ≠ 0 := by
    -- Compute `eps0^2 * lagWt w q.1 * (w q.1 + w r)^3 = C0 (lagWt w0 q) * (eps0^2 * C0 (w0 q)^2 + 1)`!
    have hterm_reg : ∀ q : R,
        (eps0 (K := K) : RatFunc K) ^ 2 * (lagWt w q.1 * (w q.1 + w r) ^ 3) =
          ((C0 (lagWt w0 q) * (eps0 ^ 2 * C0 (w0 q) ^ 2 + 1) : Reg0 K) : RatFunc K) := fun q => by
      have hlag : (w q.1 + w r) * lagWt w q.1 = algebraMap K (RatFunc K) (lagWt w0 q) := by
        unfold lagWt
        have hr_mem : r ∈ (Finset.univ : Finset V).erase q.1 := Finset.mem_erase.mpr ⟨q.2.symm, Finset.mem_univ r⟩
        rw [← Finset.mul_prod_erase _ _ hr_mem, mul_inv, char2_sub_eq_add, ← mul_assoc,
          mul_inv_cancel₀ (by rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr fun h => q.2 (hw_inj h)), one_mul,
          map_inv₀, map_prod]
        congr 1
        refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
          (fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun v hv => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
          (fun v hv => by
            have hva : v ≠ r := (Finset.mem_erase.mp hv).1
            simp [w, q.2, hva, C0_val])
      have hsq : (w q.1 + w r) ^ 2 = (C0 (w0 q) : RatFunc K) ^ 2 + ((eps0 (K := K) : RatFunc K) ^ 2)⁻¹ := by
        rw [char2_add_sq]
        simp only [w, q.2, ↓reduceDIte, inv_pow]; rfl
      calc
        (eps0 (K := K) : RatFunc K) ^ 2 * (lagWt w q.1 * (w q.1 + w r) ^ 3)
          = (eps0 (K := K) : RatFunc K) ^ 2 * (((w q.1 + w r) * lagWt w q.1) * (w q.1 + w r) ^ 2) := by ring
        _ = (eps0 (K := K) : RatFunc K) ^ 2 * (algebraMap K (RatFunc K) (lagWt w0 q) *
              ((C0 (w0 q) : RatFunc K) ^ 2 + ((eps0 (K := K) : RatFunc K) ^ 2)⁻¹)) := by rw [hlag, hsq]
        _ = algebraMap K (RatFunc K) (lagWt w0 q) *
              ((eps0 (K := K) : RatFunc K) ^ 2 * (C0 (w0 q) : RatFunc K) ^ 2 +
                (eps0 (K := K) : RatFunc K) ^ 2 * ((eps0 (K := K) : RatFunc K) ^ 2)⁻¹) := by ring
        _ = _ := by
            rw [mul_inv_cancel₀ (pow_ne_zero 2 eps0_ne_zero)]
            simp [C0_val]
    let A_LS : Matrix (Fin (s * (e₂' + 1))) (Fin (s * (e₂' + 1))) (Reg0 K) :=
      Matrix.of fun i j =>
        let cm := finProdFinEquiv.symm j
        ∑ q : R, C0 (tourEntry (K := K) (ind cm.1 q.1)) *
          (C0 (lagWt w0 q) * (eps0 ^ 2 * C0 (w0 q) ^ 2 + 1)) * C0 (w0 q) ^ (i.1 + cm.2.1)
    have hscaled : ((eps0 (K := K) : RatFunc K) ^ 2 • (1 : Matrix (Fin (s * (e₂' + 1))) _ (RatFunc K))) *
        LSmatSq w r (e₂' + 1) ind * 1 = A_LS.map (Reg0 K).subtype := by
      rw [Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, LSmatSq, LSmat, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply,
        Matrix.map_apply, A_LS]
      rw [map_sum, sum_split_a r, hind _]
      simp only [tourEntry_zero, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [map_mul, map_pow, Subring.coe_subtype]
      have hteC : (C0 (tourEntry (K := K) (ind (finProdFinEquiv.symm j).1 q.1)) : RatFunc K) =
          tourEntry (K := RatFunc K) (ind (finProdFinEquiv.symm j).1 q.1) := by
        rw [C0_val, tourEntry_map]
      rw [hteC, ← Subring.coe_mul, ← hterm_reg q]
      simp only [w, q.2, ↓reduceDIte]
      ring
    have hev0 : A_LS.map eval0 = HmatSq w0 (e₂' + 1) (fun c q => ind c q.1) := by
      ext i j
      simp only [Matrix.map_apply, A_LS, HmatSq, Hmat, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply, map_sum, map_mul, map_add, map_pow,
        map_one, eval0_C0, eval0_eps0, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add, mul_one]
      rfl
    exact det_ne_zero_of_scaled_reg0 (LSmatSq w r (e₂' + 1) ind) _ 1 A_LS hscaled (by rw [hev0]; exact hH)
  exact mul_ne_zero (pow_ne_zero 2 hLS_ne) hB_rf

end Theorem15

/-! ### Section 4: Theorem 1.6 (`CLEAN ACCEPT` — Exact Matroid-Union IFF Characterization of `H^{(s, e₂)}`) -/

section Theorem16

open scoped Matrix

lemma tourEntry_mul {K : Type*} [Ring K] (a b : ZMod 2) :
    tourEntry (K := K) (a * b) = tourEntry a * tourEntry b := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> simp [tourEntry]

lemma tourEntry_sum {ι K : Type*} [Ring K] [CharP K 2] (s : Finset ι) (f : ι → ZMod 2) :
    tourEntry (K := K) (∑ i ∈ s, f i) = ∑ i ∈ s, tourEntry (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tourEntry]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tourEntry_add, ih]

/-- Affine-column linear independence of `[E | 1_R]` over `ZMod 2`. -/
def AffColIndep {R : Type*} {s : ℕ} (E : Fin s → R → ZMod 2) : Prop :=
  ∀ (c : Fin s → ZMod 2) (α : ZMod 2),
    (∀ q : R, (∑ j : Fin s, c j * E j q) + α = 0) → (∀ j : Fin s, c j = 0) ∧ α = 0

/-- Right-column-operation invariance of `HmatSq` under any `ZMod 2` matrix `M : Matrix (Fin s) (Fin s) (ZMod 2)`:
`HmatSq w e₂ (fun c q => ∑ j, M j c * E j q) = HmatSq w e₂ E * (M_block)`.
In particular, if `M.det = 1`, then `(HmatSq w e₂ E').det = (HmatSq w e₂ E).det`! -/
lemma HmatSq_col_mul_det {R K : Type*} [Fintype R] [DecidableEq R] [Field K] [CharP K 2]
    (w : R → K) {s : ℕ} (e₂ : ℕ) (E : Fin s → R → ZMod 2)
    (M : Matrix (Fin s) (Fin s) (ZMod 2)) (hM : M.det = 1) :
    (HmatSq w e₂ (fun c q => ∑ j : Fin s, M j c * E j q)).det = (HmatSq w e₂ E).det := by
  let MK : Matrix (Fin s) (Fin s) K := M.map (tourEntry (K := K))
  have hMK_det : MK.det = 1 := by
    let φ : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
    have hφ : ∀ x : ZMod 2, tourEntry (K := K) x = φ x := fun x => by
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 x with rfl | rfl <;> simp [tourEntry, φ]
    have hEq : MK = M.map φ := by ext i j; exact hφ (M i j)
    rw [hEq, map_det_eq, hM, map_one]
  let B : Matrix (Fin (s * e₂)) (Fin (s * e₂)) K :=
    (Matrix.blockDiagonal (fun _ : Fin e₂ => MK)).reindex finProdFinEquiv finProdFinEquiv
  have hB_det : B.det = 1 := by
    simp only [B, Matrix.det_reindex_self, Matrix.det_blockDiagonal, hMK_det, Finset.prod_const_one]
  have hmul : HmatSq w e₂ (fun c q => ∑ j : Fin s, M j c * E j q) = HmatSq w e₂ E * B := by
    ext i k
    simp only [HmatSq, Hmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Matrix.of_apply, Matrix.mul_apply, B, Matrix.blockDiagonal_apply,
      MK, Matrix.map_apply]
    set cm := finProdFinEquiv.symm k
    calc
      (∑ q : R, tourEntry (K := K) (∑ j : Fin s, M j cm.1 * E j q) * lagWt w q * w q ^ (i.1 + cm.2.1))
        = ∑ q : R, ∑ j : Fin s, tourEntry (K := K) (E j q) * lagWt w q * w q ^ (i.1 + cm.2.1) *
            tourEntry (K := K) (M j cm.1) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [tourEntry_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [tourEntry_mul]; ring
      _ = ∑ j : Fin s, (∑ q : R, tourEntry (K := K) (E j q) * lagWt w q * w q ^ (i.1 + cm.2.1)) *
            tourEntry (K := K) (M j cm.1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = _ := by
          symm
          rw [← Equiv.sum_comp finProdFinEquiv]
          simp only [Equiv.symm_apply_apply]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single cm.2]
          · simp
          · intro sh _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ cm.2) h
  rw [hmul, Matrix.det_mul, hB_det, mul_one]

/-- **Polynomial & Generic-Field Specialization Bridge for `HmatSq`:**
If there exists SOME char-2 field `K` and injective `w : R → K` with `(HmatSq w e₂ E).det ≠ 0`,
then for ANY `N : ℕ` and ANY injective embedding `ι : R ↪ Fin N`, we have
`(HmatSq (fun q => genNodes N (ZMod 2) (ι q)) e₂ E).det ≠ 0` over `GenField N (ZMod 2)`! -/
theorem HmatSq_embed_genField {R : Type} [Fintype R] [DecidableEq R]
    {s : ℕ} (e₂ : ℕ) (E : Fin s → R → ZMod 2)
    (hwit : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R → K),
      Function.Injective w ∧ (HmatSq w e₂ E).det ≠ 0)
    {N : ℕ} (ι : R ↪ Fin N) :
    (HmatSq (fun q : R => genNodes N (ZMod 2) (ι q)) e₂ E).det ≠ 0 := by
  rcases hwit with ⟨K, _, _, w, hw, hdetK⟩
  let m := Fintype.card R
  let eR : R ≃ Fin m := Fintype.equivFin R
  -- Clear denominators of `HmatSq` into `MvPolynomial (Fin m) (ZMod 2)`:
  let Hpoly : Matrix (Fin (s * e₂)) (Fin (s * e₂)) (MvPolynomial (Fin m) (ZMod 2)) :=
    Matrix.of fun i j =>
      let cm := finProdFinEquiv.symm j
      ∑ q : R, MvPolynomial.C (E cm.1 q) * deltaComplPoly m (ZMod 2) (eR q) *
        MvPolynomial.X (eR q) ^ (i.1 + cm.2.1)
  have hHpoly_eval : ∀ {F : Type} [Field F] [CharP F 2] (wF : R → F) (hwF : Function.Injective wF),
      Hpoly.map (MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) F) (wF ∘ eR.symm)) =
        (MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) F) (wF ∘ eR.symm) (deltaAllPoly m (ZMod 2))) •
          HmatSq wF e₂ E := by
    intro F _ _ wF hwF
    have hwF' : Function.Injective (wF ∘ eR.symm) := hwF.comp eR.symm.injective
    have hte : ∀ b : ZMod 2,
        MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) F) (wF ∘ eR.symm) (MvPolynomial.C b) =
          tourEntry (K := F) b := fun b => by
      rw [MvPolynomial.eval₂_C]
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz2 b with rfl | rfl <;> simp [tourEntry]
    have hlag : ∀ q : R, Harborth.Paper1.lagrangeWeight (wF ∘ eR.symm) (eR q) = lagWt wF q := fun q => by
      rw [← lagWt_eq_lagrangeWeight, lagWt_reindex eR.symm wF (eR q), eR.symm_apply_apply]
    ext i j
    simp only [Matrix.map_apply, Hpoly, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      HmatSq, Hmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
      MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
      hte, eval₂_deltaCompl_eq _ hwF', hlag, Function.comp_apply, Equiv.symm_apply_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  -- Step 1: `Hpoly.det ≠ 0` in `MvPolynomial (Fin m) (ZMod 2)` via witness `(K, w)`!
  have hP_ne : Hpoly.det ≠ 0 := by
    apply zmod2_poly_ne_zero_of_eval_ne_zero Hpoly.det (w ∘ eR.symm)
    have hmap := congrArg Matrix.det (hHpoly_eval w hw)
    change (Hpoly.map (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR.symm))).det = _ at hmap
    rw [map_det_eq, Matrix.det_smul] at hmap
    change MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) (w ∘ eR.symm) Hpoly.det ≠ 0
    rw [hmap]
    exact mul_ne_zero (pow_ne_zero _ (eval₂_deltaAllPoly_ne_zero _ (hw.comp eR.symm.injective))) hdetK
  -- Step 2: Evaluate `Hpoly` at `wG := genNodes N (ZMod 2) ∘ ι` in `GenField N (ZMod 2)`!
  let G := GenField N (ZMod 2)
  let wG : R → G := fun q => genNodes N (ZMod 2) (ι q)
  have hwG : Function.Injective wG := (genNodes_injective N (ZMod 2)).comp ι.injective
  have hmapG := congrArg Matrix.det (hHpoly_eval wG hwG)
  change (Hpoly.map (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) G) (wG ∘ eR.symm))).det = _ at hmapG
  rw [map_det_eq, Matrix.det_smul] at hmapG
  -- Identify `eval₂Hom _ (wG ∘ eR.symm)` with `(algebraMap _ G).comp (MvPolynomial.rename (ι ∘ eR.symm))`!
  have hren_eq : MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) G) (wG ∘ eR.symm) =
      (algebraMap (MvPolynomial (Fin N) (ZMod 2)) G).comp (MvPolynomial.rename (ι ∘ eR.symm)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz2 a with rfl | rfl <;> simp
    · intro k
      simp [wG, genNodes]; rfl
  rw [hren_eq, RingHom.comp_apply] at hmapG
  intro h0
  rw [h0, mul_zero] at hmapG
  have hren0 : MvPolynomial.rename (ι ∘ eR.symm) Hpoly.det = 0 :=
    IsFractionRing.injective _ _ (hmapG.trans (map_zero _).symm)
  exact hP_ne (MvPolynomial.rename_injective (ι ∘ eR.symm) (ι.injective.comp eR.symm.injective)
    (hren0.trans (map_zero _).symm))

/-- **Lemma 4 (`det_WtildeE_ne_zero` — `e₂ = 1` Case of Theorem 1.6):**
For EVERY `s ≥ 1`, finite set `R` with `Fintype.card R ≥ s + 1`, and `E : Fin s → R → ZMod 2`
satisfying `AffColIndep E` (`rk([E | 1_R]) = s + 1`), there exists a char-2 field `K : Type`
and injective `w : R → K` such that `(HmatSq w 1 E).det ≠ 0`! -/
theorem det_WtildeE_ne_zero :
    ∀ (s : ℕ) (_ : 1 ≤ s) (R : Type) [Fintype R] [DecidableEq R]
      (_ : s + 1 ≤ Fintype.card R) (E : Fin s → R → ZMod 2) (_ : AffColIndep E),
      ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R → K),
        Function.Injective w ∧ (HmatSq w 1 E).det ≠ 0 := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s' ih =>
    intro _ R _ _ hcard E hIndep
    -- Pick two vertices `a ≠ b` in `R` where SOME column `j₀` of `E` differs (`E j₀ a ≠ E j₀ b`)!
    have hex_diff : ∃ (a b : R) (j₀ : Fin (s' + 1)), a ≠ b ∧ E j₀ a ≠ E j₀ b := by
      have hne_R : Nonempty R := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨b⟩ := hne_R
      by_contra hall
      push Not at hall
      -- Every column `j` is constant with value `E j b`! Pick `j = 0` to get `E 0 + E 0 b * 1 = 0`!
      have hdep := hIndep (Pi.single 0 1) (E 0 b) (fun q => by
        have hq : E 0 q = E 0 b := by
          by_cases hqb : q = b
          · rw [hqb]
          · exact hall q b 0 hqb
        rw [Finset.sum_eq_single (0 : Fin (s' + 1))]
        · simp [hq, char2_add_self]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h)
      have h01 : (Pi.single (0 : Fin (s' + 1)) (1 : ZMod 2) : Fin (s' + 1) → ZMod 2) 0 = 0 := hdep.1 0
      simp at h01
    rcases hex_diff with ⟨a, b, j₀, hab, hj₀⟩
    -- Build invertible `ZMod 2` column-op matrix `M` (`M.det = 1`) swapping `0 ↔ j₀` then eliminating `E j a ≠ E j b` for `j ≥ 1`!
    let E1 : Fin (s' + 1) → R → ZMod 2 := fun c q => E (Equiv.swap 0 j₀ c) q
    have hE1_0 : E1 0 a + E1 0 b = 1 := by
      have hne : E1 0 a ≠ E1 0 b := by simpa [E1] using hj₀
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz2 (E1 0 a) with h1 | h1 <;> rcases hz2 (E1 0 b) with h2 | h2 <;> simp_all
    let M_swap : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod 2) :=
      Matrix.of fun j c => if j = Equiv.swap 0 j₀ c then 1 else 0
    have hM_swap_det : M_swap.det = 1 := by
      have hperm : M_swap = (1 : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod 2)).submatrix id (Equiv.swap 0 j₀) := by
        ext j c; simp [M_swap, Matrix.one_apply]
      rw [hperm, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_one, Matrix.det_permute,
        Matrix.det_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (0 : Fin (s' + 1)) j₀)) with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]; simp [char2_neg_eq]
    have hE1_eq : E1 = fun c q => ∑ j : Fin (s' + 1), M_swap j c * E j q := by
      funext c q; simp [E1, M_swap]
    -- Step 2 column op `M_elim` (unit upper-triangular, `det = 1`): for `c ≠ 0`, add `(E1 c a + E1 c b)` times col `0` to col `c`!
    let M_elim : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod 2) :=
      Matrix.of fun j c =>
        if j = c then 1 else if j = 0 then E1 c a + E1 c b else 0
    have hM_elim_det : M_elim.det = 1 := by
      have htri : M_elim.BlockTriangular id := by
        intro j c hlt
        have hlt' : c.1 < j.1 := hlt
        have hne1 : j ≠ c := fun h => by subst h; omega
        have hne0 : j ≠ 0 := fun h => by subst h; simp at hlt'
        simp [M_elim, hne1, hne0]
      rw [Matrix.det_of_isUpperTriangular htri]
      refine Finset.prod_eq_one fun i _ => by simp [M_elim]
    let E2 : Fin (s' + 1) → R → ZMod 2 := fun c q => ∑ j : Fin (s' + 1), M_elim j c * E1 j q
    have hE2_0 : E2 0 a + E2 0 b = 1 := by
      have h0 : ∀ q, E2 0 q = E1 0 q := fun q => by
        dsimp only [E2]
        rw [Finset.sum_eq_single 0]
        · simp [M_elim]
        · intro j _ hne; simp [M_elim, hne]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [h0 a, h0 b, hE1_0]
    have hE2_succ : ∀ (c : Fin s') (q : R), E2 c.succ q = E1 c.succ q + (E1 c.succ a + E1 c.succ b) * E1 0 q := by
      intro c q
      dsimp only [E2]
      have hpair : ∀ j : Fin (s' + 1), M_elim j c.succ * E1 j q =
          (if j = c.succ then E1 c.succ q else 0) +
          (if j = 0 then (E1 c.succ a + E1 c.succ b) * E1 0 q else 0) := fun j => by
        by_cases h1 : j = c.succ
        · subst h1; simp [M_elim, Fin.succ_ne_zero]
        · by_cases h2 : j = 0
          · subst h2; simp [M_elim, h1]
          · simp [M_elim, h1, h2]
      simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hE2_eq_ab : ∀ c : Fin s', E2 c.succ a = E2 c.succ b := fun c => by
      have hdiff : E2 c.succ a + E2 c.succ b = 0 := by
        rw [hE2_succ, hE2_succ]
        calc
          E1 c.succ a + (E1 c.succ a + E1 c.succ b) * E1 0 a +
            (E1 c.succ b + (E1 c.succ a + E1 c.succ b) * E1 0 b)
            = (E1 c.succ a + E1 c.succ b) * (1 + (E1 0 a + E1 0 b)) := by ring
          _ = (E1 c.succ a + E1 c.succ b) * (1 + 1) := by rw [hE1_0]
          _ = 0 := by rw [char2_add_self, mul_zero]
      have := congrArg (· + E2 c.succ b) hdiff
      rw [add_assoc, char2_add_self, add_zero, zero_add] at this
      exact this
    -- Note `E2` is obtained from `E` via invertible column ops, so it suffices to find `(K, w)` with `(HmatSq w 1 E2).det ≠ 0`!
    have hdet_eq : ∀ {K : Type} [Field K] [CharP K 2] (w : R → K),
        (HmatSq w 1 E2).det = (HmatSq w 1 E).det := fun w => by
      rw [HmatSq_col_mul_det w 1 E1 M_elim hM_elim_det, hE1_eq,
        HmatSq_col_mul_det w 1 E M_swap hM_swap_det]
    -- Split `s' = 0` (base case `s = 1`) vs `s' ≥ 1` (inductive step)!
    cases s' with
    | zero =>
      -- Base case `s = 1`: `R' = {v : R // v ≠ a}`, pick generic `w0` on `R'` in `K := GenField (Fintype.card R') (ZMod 2)`!
      let R' := {v : R // v ≠ a}
      let K := GenField (Fintype.card R') (ZMod 2)
      let w0 : R' → K := fun q => genNodes (Fintype.card R') (ZMod 2) (Fintype.equivFin R' q)
      have hw0 : Function.Injective w0 :=
        (genNodes_injective _ (ZMod 2)).comp (Fintype.equivFin R').injective
      let w : R → RatFunc K := coalNodes hab w0
      refine ⟨RatFunc K, inferInstance, inferInstance, w, coalNodes_injective hab hw0, ?_⟩
      rw [← hdet_eq w]
      -- `HmatSq w 1 E2` is a `1 × 1` matrix with entry `∑ q : R, tourEntry (E2 0 q) * lagWt w q`!
      let A1 : Matrix (Fin (1 * 1)) (Fin (1 * 1)) (Reg0 K) :=
        Matrix.of fun _ _ => ∑ q : R, C0 (tourEntry (K := K) (E2 0 q)) * epsLagAllReg0 hab hw0 q
      have hscaled : ((eps0 (K := K) : RatFunc K) • (1 : Matrix (Fin (1 * 1)) _ (RatFunc K))) *
          HmatSq w 1 E2 * 1 = A1.map (Reg0 K).subtype := by
        rw [Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
        ext i j
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        subst hi; subst hj
        simp only [Matrix.smul_apply, smul_eq_mul, HmatSq, Hmat, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply,
          Matrix.map_apply, A1]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [map_mul, Subring.coe_subtype, epsLagAllReg0_val]
        have hteC : (C0 (tourEntry (K := K) (E2 0 q)) : RatFunc K) = tourEntry (K := RatFunc K) (E2 0 q) := by
          rw [C0_val, tourEntry_map]
        have h00 : (finProdFinEquiv.symm (0 : Fin (1 * 1))) = (0, 0) := by
          ext <;> simp
        rw [h00, hteC]
        simp only [Fin.val_zero, add_zero, pow_zero, mul_one]
        ring
      have hA1_det : (A1.map eval0).det ≠ 0 := by
        rw [Matrix.det_fin_one]
        simp only [Matrix.map_apply, A1, Matrix.of_apply, map_sum, map_mul, eval0_C0, eval0_epsLagAllReg0]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hb_mem : b ∈ (Finset.univ : Finset R).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_mem]
        have hrest : (∑ q ∈ ((Finset.univ : Finset R).erase a).erase b,
            tourEntry (K := K) (E2 0 q) * if q = a ∨ q = b then lagWt w0 ⟨b, hab.symm⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun q hq => by
            have hqb : q ≠ b := (Finset.mem_erase.mp hq).1
            have hqa : q ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
            simp [hqa, hqb]
        rw [hrest, add_zero, if_pos (Or.inl rfl), if_pos (Or.inr rfl), ← add_mul, ← tourEntry_add,
          hE2_0, tourEntry_one, one_mul]
        exact lagWt_ne_zero hw0 ⟨b, hab.symm⟩
      exact det_ne_zero_of_scaled_reg0 (HmatSq w 1 E2) _ 1 A1 hscaled hA1_det
    | succ s'' =>
      -- Inductive step `s = s'' + 2 ≥ 2`: restrict `E2` (cols `1..s''+1`) to `R' = {v : R // v ≠ a}`!
      let R' := {v : R // v ≠ a}
      have hcard' : (s'' + 1) + 1 ≤ Fintype.card R' := by
        have hR' : Fintype.card R' = (Finset.univ.erase a).card := by
          rw [Fintype.card_subtype]; congr 1; ext v; simp
        rw [hR', Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        omega
      let E' : Fin (s'' + 1) → R' → ZMod 2 := fun c q => E2 c.succ q.1
      have hIndep' : AffColIndep E' := by
        intro c α hrel
        -- Extend `hrel` from `R'` to ALL of `R` using `E2 c.succ a = E2 c.succ b`!
        have hrel_all : ∀ q : R, (∑ j : Fin (s'' + 1), c j * E2 j.succ q) + α = 0 := fun q => by
          by_cases hqa : q = a
          · subst hqa
            have hb_rel := hrel ⟨b, hab.symm⟩
            simpa only [E', hE2_eq_ab] using hb_rel
          · exact hrel ⟨q, hqa⟩
        -- Express `∑ j, c j * E2 j.succ q` as a linear combination of `E` via `M_swap * M_elim`!
        let c_ext : Fin (s'' + 2) → ZMod 2 := Fin.cons 0 c
        have hE2_rel : ∀ q : R, (∑ j : Fin (s'' + 2), c_ext j * E2 j q) + α = 0 := fun q => by
          rw [Fin.sum_univ_succ]; simp [c_ext, hrel_all q]
        let c_orig : Fin (s'' + 2) → ZMod 2 := fun i =>
          ∑ j : Fin (s'' + 2), M_swap i j * (∑ k : Fin (s'' + 2), M_elim j k * c_ext k)
        have horig_rel : ∀ q : R, (∑ i : Fin (s'' + 2), c_orig i * E i q) + α = 0 := fun q => by
          have hE1_sum : ∀ j : Fin (s'' + 2), (∑ i : Fin (s'' + 2), M_swap i j * E i q) = E1 j q := fun j =>
            (congrFun (congrFun hE1_eq j) q).symm
          have hsum : (∑ i : Fin (s'' + 2), c_orig i * E i q) = ∑ k : Fin (s'' + 2), c_ext k * E2 k q := by
            dsimp only [c_orig, E2]
            calc
              (∑ i, (∑ j, M_swap i j * (∑ k, M_elim j k * c_ext k)) * E i q)
                = ∑ j, ∑ i, (M_swap i j * (∑ k, M_elim j k * c_ext k)) * E i q := by
                  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              _ = ∑ j, (∑ k, M_elim j k * c_ext k) * E1 j q := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← hE1_sum j, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ k, c_ext k * (∑ j, M_elim j k * E1 j q) := by
                  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by ring
          rw [hsum, hE2_rel q]
        rcases hIndep c_orig α horig_rel with ⟨hc_orig0, hα0⟩
        -- Since `(M_swap * M_elim).det = 1`, `c_orig = 0 → c_ext = 0`!
        have hmul_v : (M_swap * M_elim).mulVec c_ext = 0 := by
          funext i
          have h0 := hc_orig0 i
          change ∑ k : Fin (s'' + 2), (M_swap * M_elim) i k * c_ext k = 0
          rw [← h0]
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, c_orig]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        have hdet1 : (M_swap * M_elim).det ≠ 0 := by
          rw [Matrix.det_mul, hM_swap_det, hM_elim_det, mul_one]; exact one_ne_zero
        have hcext0 : c_ext = 0 := by
          by_contra hne
          exact hdet1 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c_ext, hne, hmul_v⟩)
        exact ⟨fun j => by simpa [c_ext] using congrFun hcext0 j.succ, hα0⟩
      -- Apply IH to `E'` on `R'`!
      rcases ih (by omega) R' hcard' E' hIndep' with ⟨K, _, _, w0, hw0, hdet'⟩
      let u : K := w0 ⟨b, hab.symm⟩
      let C : K := lagWt w0 ⟨b, hab.symm⟩
      let w : R → RatFunc K := coalNodes hab w0
      let wR : R → Reg0 K := coalNodesReg0 hab w0
      refine ⟨RatFunc K, inferInstance, inferInstance, w, coalNodes_injective hab hw0, ?_⟩
      rw [← hdet_eq w]
      -- Apply row transform `P` on `Fin ((s'' + 2) * 1)`: row `0` scaled by `eps0`, row `i.succ` replaced by `(X + C0 u) * X^i`!
      let n := s'' + 2
      let e1 : Fin (n * 1) ≃ Fin n := finCongr (mul_one n)
      let e1' : Fin ((s'' + 1) * 1) ≃ Fin (s'' + 1) := finCongr (mul_one (s'' + 1))
      let P : Matrix (Fin (n * 1)) (Fin (n * 1)) (RatFunc K) := Matrix.of fun i j =>
        Fin.cases (if e1 j = 0 then (eps0 (K := K) : RatFunc K) else 0)
          (fun i' => if e1 j = i'.succ then 1 else if e1 j = i'.castSucc then (C0 u : RatFunc K) else 0)
          (e1 i)
      let A : Matrix (Fin (n * 1)) (Fin (n * 1)) (Reg0 K) := Matrix.of fun i j =>
        let c : Fin n := (finProdFinEquiv.symm j).1
        Fin.cases
          (∑ q : R, C0 (tourEntry (K := K) (E2 c q)) * epsLagAllReg0 hab hw0 q)
          (fun i' => ∑ q : R', C0 (tourEntry (K := K) (E2 c q.1)) *
            shiftedLagReg0 hab hw0 q * wR q.1 ^ i'.1)
          (e1 i)
      have hscaled : P * HmatSq w 1 E2 * 1 = A.map (Reg0 K).subtype := by
        rw [Matrix.mul_one]
        have hwa_u : w a + (C0 u : RatFunc K) = 0 := by
          simp only [w, coalNodes, coalNodesReg0_a, u]; exact char2_add_self _
        have hteC : ∀ x : ZMod 2, (C0 (tourEntry (K := K) x) : RatFunc K) = tourEntry (K := RatFunc K) x :=
          fun x => by rw [C0_val, tourEntry_map]
        ext i j
        simp only [Matrix.mul_apply, Matrix.map_apply, A, Matrix.of_apply, HmatSq, Hmat,
          Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
        set c := (finProdFinEquiv.symm j).1
        have hsh0 : (finProdFinEquiv.symm j).2.1 = 0 := by omega
        -- Reindex sum over `k : Fin (n * 1)` via `e1.symm : Fin n ≃ Fin (n * 1)`
        rw [← Equiv.sum_comp e1.symm]
        simp only [P, Matrix.of_apply, Equiv.apply_symm_apply]
        refine Fin.cases ?_ (fun i' => ?_) (e1 i)
        · simp only [Fin.cases_zero, map_sum, map_mul, Subring.coe_subtype, epsLagAllReg0_val, hteC]
          rw [Finset.sum_eq_single (0 : Fin n)]
          · simp only [↓reduceIte, Finset.mul_sum, hsh0, add_zero]
            have h0v : (e1.symm (0 : Fin n)).1 = 0 := rfl
            rw [h0v]; simp only [pow_zero, mul_one]
            refine Finset.sum_congr rfl fun q _ => by ring
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [Fin.cases_succ, map_sum, map_mul, map_pow, Subring.coe_subtype,
            shiftedLagReg0_val, hteC, hsh0, add_zero]
          have hpair : ∀ k : Fin n,
              (if k = i'.succ then (1 : RatFunc K) else if k = i'.castSucc then C0 u else 0) *
                (∑ q : R, tourEntry (K := RatFunc K) (E2 c q) * lagWt w q * w q ^ (e1.symm k).1) =
              (if k = i'.succ then ∑ q : R, tourEntry (K := RatFunc K) (E2 c q) * lagWt w q * w q ^ (i'.1 + 1) else 0) +
              (if k = i'.castSucc then (C0 u : RatFunc K) * ∑ q : R, tourEntry (K := RatFunc K) (E2 c q) * lagWt w q * w q ^ i'.1 else 0) := fun k => by
            have hne : i'.succ ≠ i'.castSucc := by intro h; have := congrArg Fin.val h; simp at this
            by_cases h1 : k = i'.succ
            · subst h1; have hv : (e1.symm i'.succ).1 = i'.1 + 1 := rfl; simp [hne, hv]
            · by_cases h2 : k = i'.castSucc
              · subst h2; have hv : (e1.symm i'.castSucc).1 = i'.1 := rfl; simp [h1, hv]
              · simp [h1, h2]
          simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
          rw [sum_split_a a]
          have ha0 : tourEntry (K := RatFunc K) (E2 c a) * lagWt w a * w a ^ (i'.1 + 1) +
              (C0 u : RatFunc K) * (tourEntry (K := RatFunc K) (E2 c a) * lagWt w a * w a ^ i'.1) = 0 := by
            calc _ = tourEntry (K := RatFunc K) (E2 c a) * lagWt w a * w a ^ i'.1 * (w a + C0 u) := by
                    rw [pow_succ]; ring
              _ = 0 := by rw [hwa_u, mul_zero]
          rw [ha0, zero_add]
          refine Finset.sum_congr rfl fun q _ => by
            dsimp only [w, wR, coalNodes]; rw [pow_succ]; ring
      -- Evaluate `(A.map eval0).det` by showing `A.map eval0` is block upper-triangular with `(0, 0)` = `C` and bottom-right = `HmatSq w0 1 E'`!
      have hA_det0 : (A.map eval0).det ≠ 0 := by
        let eSplit : (Unit ⊕ Fin ((s'' + 1) * 1)) ≃ Fin (n * 1) :=
          { toFun := fun
              | Sum.inl () => e1.symm 0
              | Sum.inr k => e1.symm (e1' k).succ
            invFun := fun i => Fin.cases (Sum.inl ()) (fun i' => Sum.inr (e1'.symm i')) (e1 i)
            left_inv := fun
              | Sum.inl () => by simp
              | Sum.inr k => by simp
            right_inv := fun i => by
              cases hi : e1 i using Fin.cases with
              | zero =>
                have h := e1.symm_apply_apply i; rw [hi] at h
                simpa [hi] using h
              | succ i' =>
                have h := e1.symm_apply_apply i; rw [hi] at h
                simpa [hi] using h }
        let A_blk := (A.map eval0).reindex eSplit.symm eSplit.symm
        have hA_blk_eq : A_blk = Matrix.fromBlocks
            (Matrix.of fun _ _ => C) 0
            (Matrix.of fun k _ => (A.map eval0) (eSplit (Sum.inr k)) (eSplit (Sum.inl ())))
            (HmatSq w0 1 E') := by
          -- Helper: for `c : Fin n`, `finProdFinEquiv.symm (e1.symm c) = (c, 0)`!
          have hfp0 : ∀ k : Fin n, (finProdFinEquiv.symm (e1.symm k)).1 = k := fun k => by
            apply Fin.ext; change k.1 / 1 = k.1; exact Nat.div_one k.1
          ext x y
          cases x with
          | inl u1 =>
            cases y with
            | inl u2 =>
              simp only [A_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
                Matrix.fromBlocks_apply₁₁, Matrix.map_apply, A, Matrix.of_apply, eSplit, Equiv.coe_fn_mk,
                Equiv.apply_symm_apply, Fin.cases_zero, hfp0, map_sum, map_mul, eval0_C0, eval0_epsLagAllReg0]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              have hb_mem : b ∈ (Finset.univ : Finset R).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
              rw [← Finset.add_sum_erase _ _ hb_mem]
              have hrest : (∑ q ∈ ((Finset.univ : Finset R).erase a).erase b,
                  tourEntry (K := K) (E2 0 q) * if q = a ∨ q = b then C else 0) = 0 :=
                Finset.sum_eq_zero fun q hq => by
                  have hqb : q ≠ b := (Finset.mem_erase.mp hq).1
                  have hqa : q ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
                  simp [hqa, hqb]
              rw [hrest, add_zero, if_pos (Or.inl rfl), if_pos (Or.inr rfl), ← add_mul, ← tourEntry_add,
                hE2_0, tourEntry_one, one_mul]
            | inr k =>
              simp only [A_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
                Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.map_apply, A, Matrix.of_apply,
                eSplit, Equiv.coe_fn_mk, Equiv.apply_symm_apply, Fin.cases_zero, hfp0, map_sum,
                map_mul, eval0_C0, eval0_epsLagAllReg0]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              have hb_mem : b ∈ (Finset.univ : Finset R).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
              rw [← Finset.add_sum_erase _ _ hb_mem]
              have hrest : (∑ q ∈ ((Finset.univ : Finset R).erase a).erase b,
                  tourEntry (K := K) (E2 (e1' k).succ q) * if q = a ∨ q = b then C else 0) = 0 :=
                Finset.sum_eq_zero fun q hq => by
                  have hqb : q ≠ b := (Finset.mem_erase.mp hq).1
                  have hqa : q ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
                  simp [hqa, hqb]
              rw [hrest, add_zero, if_pos (Or.inl rfl), if_pos (Or.inr rfl), ← add_mul,
                hE2_eq_ab (e1' k), char2_add_self, zero_mul]
          | inr k₁ =>
            cases y with
            | inl u2 => rfl
            | inr k₂ =>
              simp only [A_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
                Matrix.fromBlocks_apply₂₂, Matrix.map_apply, A, Matrix.of_apply, eSplit, Equiv.coe_fn_mk,
                Equiv.apply_symm_apply, Fin.cases_succ, hfp0, map_sum, map_mul, map_pow, eval0_C0,
                eval0_shiftedLagReg0, wR, eval0_coalNodesReg0_sub, HmatSq, Hmat, Equiv.refl_symm,
                Equiv.refl_apply, E']
              have h1v : (e1' k₁).1 = k₁.1 := rfl
              have h2v : (finProdFinEquiv.symm k₂).1 = e1' k₂ := by
                apply Fin.ext; change k₂.1 / 1 = k₂.1; exact Nat.div_one k₂.1
              have h2s : (finProdFinEquiv.symm k₂).2.1 = 0 := by omega
              rw [h1v, h2v, h2s, add_zero]
        have hblk_det : A_blk.det ≠ 0 := by
          rw [hA_blk_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
          exact mul_ne_zero (lagWt_ne_zero hw0 ⟨b, hab.symm⟩) hdet'
        rwa [Matrix.det_reindex_self] at hblk_det
      exact det_ne_zero_of_scaled_reg0 (HmatSq w 1 E2) P 1 A hscaled hA_det0

/-- **Sequential `∞`-Reduction (`HmatSq_drop_vertex`):**
If `Fintype.card R > (s + 1) * e₂` and `p : R`, specializing `w p = eps0⁻¹`, `w q = C0 (w0 q)`
reduces `(HmatSq w e₂ E).det ≠ 0` on `R` to `(HmatSq w0 e₂ E|_{R \ {p}}).det ≠ 0` on `{q : R // q ≠ p}`! -/
theorem HmatSq_drop_vertex {R K : Type*} [Fintype R] [DecidableEq R] [Field K] [CharP K 2]
    {s e₂ : ℕ} (hcard : (s + 1) * e₂ < Fintype.card R)
    (p : R) (E : Fin s → R → ZMod 2)
    (w0 : {q : R // q ≠ p} → K) (hw0 : Function.Injective w0)
    (hdet0 : (HmatSq w0 e₂ (fun c q => E c q.1)).det ≠ 0) :
    ∃ w : R → RatFunc K, Function.Injective w ∧ (HmatSq w e₂ E).det ≠ 0 := by
  let R' := {q : R // q ≠ p}
  have hcardR' : (s + 1) * e₂ ≤ Fintype.card R' := by
    have hR' : Fintype.card R' = (Finset.univ.erase p).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    rw [hR', Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    omega
  let w : R → RatFunc K := fun v => if hv : v = p then (eps0 (K := K) : RatFunc K)⁻¹ else C0 (w0 ⟨v, hv⟩)
  have hw_inj : Function.Injective w := by
    intro x y hxy
    by_cases hxp : x = p <;> by_cases hyp : y = p
    · rw [hxp, hyp]
    · simp only [w, hxp, hyp, ↓reduceDIte] at hxy
      have h1 : (eps0 * C0 (w0 ⟨y, hyp⟩) : Reg0 K) = 1 := by
        apply Subtype.ext; change (eps0 (K := K) : RatFunc K) * C0 (w0 ⟨y, hyp⟩) = 1
        rw [← hxy, mul_inv_cancel₀ eps0_ne_zero]
      have := congrArg eval0 h1; simp at this
    · simp only [w, hxp, hyp, ↓reduceDIte] at hxy
      have h1 : (eps0 * C0 (w0 ⟨x, hxp⟩) : Reg0 K) = 1 := by
        apply Subtype.ext; change (eps0 (K := K) : RatFunc K) * C0 (w0 ⟨x, hxp⟩) = 1
        rw [hxy, mul_inv_cancel₀ eps0_ne_zero]
      have := congrArg eval0 h1; simp at this
    · simp only [w, hxp, hyp, ↓reduceDIte] at hxy
      have hreg : C0 (w0 ⟨x, hxp⟩) = C0 (w0 ⟨y, hyp⟩) := Subtype.ext hxy
      have hev := congrArg eval0 hreg
      simp only [eval0_C0] at hev
      exact congrArg Subtype.val (hw0 hev)
  refine ⟨w, hw_inj, ?_⟩
  -- For `q ∈ R'`: `eps0⁻¹ * lagWt w q.1 = C0 (lagWt w0 q) * (1 + eps0 * C0 (w0 q))⁻¹ ∈ Reg0 K` (`eval0 = lagWt w0 q`)!
  let invQ : R' → Reg0 K := fun q =>
    invReg0 (1 + eps0 * C0 (w0 q)) (by simp)
  have hlag_q : ∀ q : R',
      ((eps0 (K := K) : RatFunc K)⁻¹) * lagWt w q.1 = ((C0 (lagWt w0 q) * invQ q : Reg0 K) : RatFunc K) := fun q => by
    unfold lagWt
    have hp_mem : p ∈ (Finset.univ : Finset R).erase q.1 := Finset.mem_erase.mpr ⟨q.2.symm, Finset.mem_univ p⟩
    rw [← Finset.mul_prod_erase _ _ hp_mem, mul_inv, char2_sub_eq_add]
    have hrest : (∏ v ∈ ((Finset.univ : Finset R).erase q.1).erase p, (w q.1 - w v)) =
        (C0 (∏ v ∈ (Finset.univ : Finset R').erase q, (w0 q - w0 v)) : RatFunc K) := by
      rw [C0_val, map_prod]
      refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
        (fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun v hv => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
        (fun v hv => by
          have hvp : v ≠ p := (Finset.mem_erase.mp hv).1
          simp only [w, q.2, hvp, ↓reduceDIte, C0_val, map_sub]; rfl)
    have hfac : (w q.1 + w p) = ((eps0 (K := K) : RatFunc K)⁻¹) * ((1 + eps0 * C0 (w0 q) : Reg0 K) : RatFunc K) := by
      simp only [w, q.2, ↓reduceDIte, Subring.coe_add, Subring.coe_one, Subring.coe_mul]
      rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ eps0_ne_zero, one_mul, add_comm]
    rw [hrest, hfac, mul_inv, inv_inv, Subring.coe_mul]
    dsimp only [invQ]
    rw [invReg0_val]
    simp only [C0_val, map_inv₀]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ eps0_ne_zero, one_mul, mul_comm]
  -- For `q = p`: `eps0⁻¹ * lagWt w p * (w p)^k = eps0^{|R'| - 1 - k} * (∏_{v ∈ R'} (1 + eps0 * C0 (w0 v)))⁻¹ ∈ Reg0 K`!
  let invP : Reg0 K :=
    invReg0 (∏ v : R', (1 + eps0 * C0 (w0 v))) (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun v _ => by simp)
  have hlag_p : ∀ (k : ℕ) (hk : k + 1 < Fintype.card R'),
      ((eps0 (K := K) : RatFunc K)⁻¹) * (lagWt w p * w p ^ k) =
        ((eps0 ^ (Fintype.card R' - 1 - k) * invP : Reg0 K) : RatFunc K) := fun k hk => by
    unfold lagWt
    have hprod : (∏ v ∈ (Finset.univ : Finset R).erase p, (w p - w v)) =
        ((eps0 (K := K) : RatFunc K)⁻¹) ^ Fintype.card R' *
          ((∏ v : R', (1 + eps0 * C0 (w0 v)) : Reg0 K) : RatFunc K) := by
      rw [SubmonoidClass.coe_finsetProd, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      symm
      refine Finset.prod_bij (fun v _ => v.1)
        (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
        (fun v _ => by
          simp only [w, v.2, ↓reduceDIte, Subring.coe_add, Subring.coe_one, Subring.coe_mul,
            char2_sub_eq_add]
          rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ eps0_ne_zero, one_mul])
    have he : (eps0 (K := K) : RatFunc K) ≠ 0 := eps0_ne_zero
    rw [hprod, mul_inv, inv_pow, inv_inv]
    simp only [w, ↓reduceDIte, inv_pow, Subring.coe_mul, Subring.coe_pow, invP, invReg0_val]
    have hexp : Fintype.card R' = (Fintype.card R' - 1 - k) + (k + 1) := by omega
    conv_lhs => rw [hexp, pow_add, pow_succ]
    field_simp [he]
  let A : Matrix (Fin (s * e₂)) (Fin (s * e₂)) (Reg0 K) := Matrix.of fun i j =>
    let cm := finProdFinEquiv.symm j
    C0 (tourEntry (K := K) (E cm.1 p)) * (eps0 ^ (Fintype.card R' - 1 - (i.1 + cm.2.1)) * invP) +
    ∑ q : R', C0 (tourEntry (K := K) (E cm.1 q.1)) * (C0 (lagWt w0 q) * invQ q) * C0 (w0 q) ^ (i.1 + cm.2.1)
  have hbound : ∀ (i : Fin (s * e₂)) (sh : Fin e₂), i.1 + sh.1 + 1 < Fintype.card R' := fun i sh => by
    have h1 : i.1 < s * e₂ := i.2
    have h2 : sh.1 < e₂ := sh.2
    have hmul : (s + 1) * e₂ = s * e₂ + e₂ := by ring
    omega
  have hscaled : (((eps0 (K := K) : RatFunc K)⁻¹) • (1 : Matrix (Fin (s * e₂)) _ (RatFunc K))) *
      HmatSq w e₂ E * 1 = A.map (Reg0 K).subtype := by
    rw [Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, HmatSq, Hmat, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply,
      Matrix.map_apply, A]
    rw [map_add, map_sum, sum_split_a p, mul_add]
    congr 1
    · simp only [map_mul, Subring.coe_subtype]
      have hteC : (C0 (tourEntry (K := K) (E (finProdFinEquiv.symm j).1 p)) : RatFunc K) =
          tourEntry (K := RatFunc K) (E (finProdFinEquiv.symm j).1 p) := by rw [C0_val, tourEntry_map]
      rw [hteC, ← Subring.coe_mul, ← hlag_p _ (hbound i _)]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [map_mul, map_pow, Subring.coe_subtype]
      have hteC : (C0 (tourEntry (K := K) (E (finProdFinEquiv.symm j).1 q.1)) : RatFunc K) =
          tourEntry (K := RatFunc K) (E (finProdFinEquiv.symm j).1 q.1) := by rw [C0_val, tourEntry_map]
      rw [hteC, ← Subring.coe_mul, ← hlag_q q]
      simp only [w, q.2, ↓reduceDIte]
      ring
  have hev0 : A.map eval0 = HmatSq w0 e₂ (fun c q => E c q.1) := by
    ext i j
    have hpos : Fintype.card R' - 1 - (i.1 + (finProdFinEquiv.symm j).2.1) ≠ 0 := by
      have := hbound i (finProdFinEquiv.symm j).2; omega
    simp only [Matrix.map_apply, A, HmatSq, Hmat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply, map_add, map_sum, map_mul, map_pow,
      eval0_C0, eval0_eps0, zero_pow hpos, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [invQ]
  exact det_ne_zero_of_scaled_reg0 (HmatSq w e₂ E) _ 1 A hscaled (by rw [hev0]; exact hdet0)

/-- **Theorem 1.6 Step 1a (Abstract-Field Hermite–Lagrange Basis Coalescing on Exact Union `R₀ = ⨆_k B_k`):**
Keeping `K` abstract avoids `whnf` unfolding `GenField` into `Localization (MvPolynomial ...)`. -/
theorem det_HmatSq_exact_bases_of_field {R K : Type} [Fintype R] [DecidableEq R]
    [Field K] [CharP K 2]
    {s e₂ : ℕ} (he₂ : 1 ≤ e₂) (E : Fin s → R → ZMod 2)
    (B : Fin e₂ → Finset R)
    (hdisj : Pairwise (fun k l => Disjoint (B k) (B l)))
    (hcardB : ∀ k : Fin e₂, (B k).card = s + 1)
    (y : {v : R // ∃ k : Fin e₂, v ∈ B k} → K) (hy_inj : Function.Injective y)
    (z : Fin e₂ → K) (hz_inj : Function.Injective z)
    (hHk_ne : ∀ k : Fin e₂,
      (HmatSq (fun q : {v : R // v ∈ B k} => y ⟨q.1, ⟨k, q.2⟩⟩) 1
        (fun c q => E c q.1)).det ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F 2) (w : {v : R // ∃ k : Fin e₂, v ∈ B k} → F),
      Function.Injective w ∧ (HmatSq w e₂ (fun c q => E c q.1)).det ≠ 0 := by
  let R₀ := {v : R // ∃ k : Fin e₂, v ∈ B k}
  have huniq : ∀ q : R₀, ∃! k : Fin e₂, q.1 ∈ B k := fun q => by
    rcases q.2 with ⟨k, hk⟩
    refine ⟨k, hk, fun l hl => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hl hk
  let blk : R₀ → Fin e₂ := fun q => (huniq q).choose
  have hblk_mem : ∀ q : R₀, q.1 ∈ B (blk q) := fun q => (huniq q).choose_spec.1
  have hblk_eq : ∀ (q : R₀) (k : Fin e₂), q.1 ∈ B k → blk q = k :=
    fun q k hk => ((huniq q).choose_spec.2 k hk).symm
  let wR : R₀ → Reg0 K := fun q => C0 (z (blk q)) + eps0 * C0 (y q)
  let w : R₀ → RatFunc K := fun q => (wR q : RatFunc K)
  have hw_inj : Function.Injective w := by
    intro q₁ q₂ hq
    have hreg : wR q₁ = wR q₂ := Subtype.ext hq
    have hev := congrArg eval0 hreg
    simp only [wR, map_add, map_mul, eval0_C0, eval0_eps0, zero_mul, add_zero] at hev
    have hblk_same : blk q₁ = blk q₂ := hz_inj hev
    have hsub : eps0 * C0 (y q₁) = eps0 * C0 (y q₂) := by
      have := congrArg (fun x : Reg0 K => x - C0 (z (blk q₁))) hreg
      simpa [wR, hblk_same] using this
    have hval : (eps0 (K := K) : RatFunc K) * C0 (y q₁) = (eps0 (K := K) : RatFunc K) * C0 (y q₂) :=
      congrArg Subtype.val hsub
    have hCeq : (C0 (y q₁) : RatFunc K) = C0 (y q₂) := mul_left_cancel₀ eps0_ne_zero hval
    exact hy_inj (by simpa using congrArg eval0 (Subtype.ext hCeq : C0 (y q₁) = C0 (y q₂)))
  refine ⟨RatFunc K, inferInstance, inferInstance, w, hw_inj, ?_⟩
  -- Compute `eps0^s * lagWt w q ∈ Reg0 K` for every `q : R₀`!
  -- Partition `univ.erase q` into same-block (`B (blk q) \ {q}`, size `s`) and other-block (`⋃_{l ≠ blk q} B l`)!
  let sameBlk (q : R₀) : Finset R₀ := (Finset.univ.erase q).filter (fun v => blk v = blk q)
  let diffBlk (q : R₀) : Finset R₀ := (Finset.univ.erase q).filter (fun v => blk v ≠ blk q)
  have hsame_card : ∀ q : R₀, (sameBlk q).card = s := fun q => by
    have hbij : (sameBlk q).card = ((B (blk q)).erase q.1).card := by
      refine Finset.card_bij (fun v _ => v.1)
        (fun v hv => by
          have h1 := (Finset.mem_filter.mp hv).1
          have h2 := (Finset.mem_filter.mp hv).2
          exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp h1).1 (Subtype.ext h), h2 ▸ hblk_mem v⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, ⟨blk q, (Finset.mem_erase.mp hv).2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩, hblk_eq _ _ (Finset.mem_erase.mp hv).2⟩, rfl⟩)
    rw [hbij, Finset.card_erase_of_mem (hblk_mem q), hcardB (blk q)]; omega
  have hdiff_eval : ∀ q : R₀,
      eval0 (∏ v ∈ diffBlk q, (wR q + wR v)) = ∏ l ∈ Finset.univ.erase (blk q), (z (blk q) + z l) ^ (s + 1) := fun q => by
    rw [map_prod]
    have hterm : ∀ v ∈ diffBlk q, eval0 (wR q + wR v) = z (blk q) + z (blk v) := fun v _ => by
      simp [wR]
    rw [Finset.prod_congr rfl hterm]
    -- Group `v ∈ diffBlk q` by `l = blk v ∈ univ.erase (blk q)`!
    rw [← Finset.prod_fiberwise_of_maps_to (g := blk) (t := Finset.univ.erase (blk q))
      (fun v hv => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩)]
    refine Finset.prod_congr rfl fun l hl => ?_
    have hlne : l ≠ blk q := (Finset.mem_erase.mp hl).1
    have hfib_card : ((diffBlk q).filter (fun v => blk v = l)).card = s + 1 := by
      have hbij : ((diffBlk q).filter (fun v => blk v = l)).card = (B l).card := by
        refine Finset.card_bij (fun v _ => v.1)
          (fun v hv => by
            have hbl := (Finset.mem_filter.mp hv).2
            exact hbl ▸ hblk_mem v)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, ⟨l, hv⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by
              have := hblk_eq ⟨v, ⟨l, hv⟩⟩ l hv
              rw [h] at this; exact hlne this.symm, Finset.mem_univ _⟩,
              by rw [hblk_eq ⟨v, ⟨l, hv⟩⟩ l hv]; exact hlne⟩,
              hblk_eq ⟨v, ⟨l, hv⟩⟩ l hv⟩, rfl⟩)
      rw [hbij, hcardB l]
    calc
      (∏ v ∈ (diffBlk q).filter (fun v => blk v = l), (z (blk q) + z (blk v)))
        = ∏ v ∈ (diffBlk q).filter (fun v => blk v = l), (z (blk q) + z l) :=
          Finset.prod_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      _ = (z (blk q) + z l) ^ (s + 1) := by rw [Finset.prod_const, hfib_card]
  have hdiff_ne0 : ∀ q : R₀, eval0 (∏ v ∈ diffBlk q, (wR q + wR v)) ≠ 0 := fun q => by
    rw [hdiff_eval q]
    refine Finset.prod_ne_zero_iff.mpr fun l hl => pow_ne_zero _ ?_
    rw [← char2_sub_eq_add]
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hl).1 (hz_inj h.symm)
  -- `epsSLag q : Reg0 K` representing `eps0^s * lagWt w q`!
  let yBk : ∀ k : Fin e₂, {v : R // v ∈ B k} → K := fun k q => y ⟨q.1, ⟨k, q.2⟩⟩
  let epsSLag : R₀ → Reg0 K := fun q =>
    C0 (lagWt (yBk (blk q)) ⟨q.1, hblk_mem q⟩) * invReg0 (∏ v ∈ diffBlk q, (wR q + wR v)) (hdiff_ne0 q)
  have hepsSLag_val : ∀ q : R₀,
      (epsSLag q : RatFunc K) = (eps0 (K := K) : RatFunc K) ^ s * lagWt w q := fun q => by
    unfold lagWt
    have hpart : (∏ v ∈ Finset.univ.erase q, (w q - w v)) =
        (∏ v ∈ sameBlk q, (w q - w v)) * (∏ v ∈ diffBlk q, (w q - w v)) :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase q) (fun v => blk v = blk q) _).symm
    have hsame_prod : (∏ v ∈ sameBlk q, (w q - w v)) =
        (eps0 (K := K) : RatFunc K) ^ s *
          (C0 (∏ v ∈ (Finset.univ : Finset {x : R // x ∈ B (blk q)}).erase ⟨q.1, hblk_mem q⟩,
            (yBk (blk q) ⟨q.1, hblk_mem q⟩ - yBk (blk q) v)) : RatFunc K) := by
      rw [C0_val, map_prod, ← hsame_card q, ← Finset.prod_const]
      have hbij : (∏ v ∈ sameBlk q, (w q - w v)) =
          ∏ v ∈ sameBlk q, (eps0 (K := K) : RatFunc K) *
            algebraMap K (RatFunc K) (y q - y v) :=
        Finset.prod_congr rfl fun v hv => by
          have hbv : blk v = blk q := (Finset.mem_filter.mp hv).2
          simp only [w, wR, hbv, Subring.coe_add, Subring.coe_mul, C0_val, char2_sub_eq_add]
          have hz0 : algebraMap K (RatFunc K) (z (blk q)) + algebraMap K (RatFunc K) (z (blk q)) = 0 :=
            char2_add_self _
          calc
            algebraMap K (RatFunc K) (z (blk q)) + (eps0 (K := K) : RatFunc K) * algebraMap K (RatFunc K) (y q) +
              (algebraMap K (RatFunc K) (z (blk q)) + (eps0 (K := K) : RatFunc K) * algebraMap K (RatFunc K) (y v))
              = (algebraMap K (RatFunc K) (z (blk q)) + algebraMap K (RatFunc K) (z (blk q))) +
                  (eps0 (K := K) : RatFunc K) * (algebraMap K (RatFunc K) (y q) + algebraMap K (RatFunc K) (y v)) := by ring
            _ = _ := by rw [hz0, zero_add, ← map_add]
      rw [hbij, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2 ▸ hblk_mem v⟩)
        (fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
          (Subtype.ext (congrArg (fun x : {x : R // x ∈ B (blk q)} => x.1) h)), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : {x : R // x ∈ B (blk q)} => x.1) h))
        (fun v hv => ⟨⟨v.1, ⟨blk q, v.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1
            (Subtype.ext (congrArg (fun x : R₀ => x.1) h)),
            Finset.mem_univ _⟩, hblk_eq _ _ v.2⟩, rfl⟩)
        (fun v hv => by simp [yBk])
    have hdiff_prod : (∏ v ∈ diffBlk q, (w q - w v)) = ((∏ v ∈ diffBlk q, (wR q + wR v) : Reg0 K) : RatFunc K) := by
      rw [SubmonoidClass.coe_finsetProd]
      exact Finset.prod_congr rfl fun v _ => by simp [w, char2_sub_eq_add]
    rw [hpart, hsame_prod, hdiff_prod, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero s eps0_ne_zero), one_mul]
    simp only [epsSLag, Subring.coe_mul, invReg0_val, C0_val, lagWt, map_inv₀]
  -- Build the Hermite–Lagrange polynomials `P_{a, k}(X) = (∏_{l ≠ k} (X + z l)^s) * (X + z k)^a`!
  let hlPoly : Fin s → Fin e₂ → K[X] := fun a k =>
    (∏ l ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (z l)) ^ s) *
      (Polynomial.X + Polynomial.C (z k)) ^ a.1
  have hhl_deg : ∀ a k, (hlPoly a k).natDegree < s * e₂ := fun a k => by
    have hd1 : (∏ l ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (z l)) ^ s).natDegree ≤ (e₂ - 1) * s := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hle : ∀ l ∈ Finset.univ.erase k, ((Polynomial.X + Polynomial.C (z l)) ^ s).natDegree ≤ s := fun l _ => by
        refine le_trans (Polynomial.natDegree_pow_le) ?_
        have h1 : (Polynomial.X + Polynomial.C (z l)).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
        calc s * (Polynomial.X + Polynomial.C (z l)).natDegree ≤ s * 1 := Nat.mul_le_mul_left s h1
          _ = s := mul_one s
      have hsum : (∑ l ∈ Finset.univ.erase k, ((Polynomial.X + Polynomial.C (z l)) ^ s).natDegree) ≤
          ∑ _l ∈ Finset.univ.erase k, s := Finset.sum_le_sum hle
      exact le_trans hsum (by simp [Finset.card_erase_of_mem])
    have hd2 : ((Polynomial.X + Polynomial.C (z k)) ^ a.1).natDegree ≤ a.1 := by
      refine le_trans (Polynomial.natDegree_pow_le) ?_
      have h1 : (Polynomial.X + Polynomial.C (z k)).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      calc a.1 * (Polynomial.X + Polynomial.C (z k)).natDegree ≤ a.1 * 1 := Nat.mul_le_mul_left a.1 h1
        _ = a.1 := mul_one a.1
    have htot : (hlPoly a k).natDegree ≤ (e₂ - 1) * s + a.1 :=
      le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add hd1 hd2)
    have hmul : (e₂ - 1) * s + s = s * e₂ := by
      cases e₂ with
      | zero => omega
      | succ e₂' => simp; ring
    have ha : a.1 < s := a.2
    omega
  -- Left multiplier `U : Matrix (Fin (s * e₂)) (Fin (s * e₂)) (RatFunc K)`:
  let U : Matrix (Fin (s * e₂)) (Fin (s * e₂)) (RatFunc K) := Matrix.of fun row i =>
    let ak := finProdFinEquiv.symm row
    (eps0 (K := K) : RatFunc K) ^ (s - ak.1.1) * C0 ((hlPoly ak.1 ak.2).coeff i.1)
  -- Helper: for any `q : R₀`, `eps0^{s - a} * lagWt w q * eval(hlPoly a k, w q)` is a `Reg0 K` element!
  let hlTermReg : Fin s → Fin e₂ → R₀ → Reg0 K := fun a k q =>
    if hbk : blk q = k then
      epsSLag q * (∏ l ∈ Finset.univ.erase k, (C0 (z k + z l) + eps0 * C0 (y q)) ^ s) * C0 (y q) ^ a.1
    else
      eps0 ^ (s - a.1) * epsSLag q *
        (C0 (y q) ^ s * (∏ l ∈ (Finset.univ.erase k).erase (blk q), (C0 (z (blk q) + z l) + eps0 * C0 (y q)) ^ s)) *
        (C0 (z (blk q) + z k) + eps0 * C0 (y q)) ^ a.1
  have hhlTerm_val : ∀ (a : Fin s) (k : Fin e₂) (q : R₀),
      (hlTermReg a k q : RatFunc K) =
        (eps0 (K := K) : RatFunc K) ^ (s - a.1) * lagWt w q *
          (∑ i : Fin (s * e₂), (C0 ((hlPoly a k).coeff i.1) : RatFunc K) * w q ^ i.1) := by
    intro a k q
    -- First evaluate the polynomial sum `∑ i, C0 ((hlPoly a k).coeff i) * w q ^ i` = `eval₂ (algebraMap K _) (w q) (hlPoly a k)`!
    have hev_sum : (∑ i : Fin (s * e₂), (C0 ((hlPoly a k).coeff i.1) : RatFunc K) * w q ^ i.1) =
        (∏ l ∈ Finset.univ.erase k, (w q + C0 (z l)) ^ s) * (w q + C0 (z k)) ^ a.1 := by
      have h1 : (hlPoly a k).eval₂ (algebraMap K (RatFunc K)) (w q) =
          ∑ i ∈ Finset.range (s * e₂), algebraMap K (RatFunc K) ((hlPoly a k).coeff i) * w q ^ i :=
        Polynomial.eval₂_eq_sum_range' (algebraMap K (RatFunc K)) (hhl_deg a k) (w q)
      rw [Fin.sum_univ_eq_sum_range (fun i => (C0 ((hlPoly a k).coeff i) : RatFunc K) * w q ^ i) (s * e₂)]
      simp_rw [C0_val]
      rw [← h1]
      simp only [hlPoly, Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow,
        Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [hev_sum]
    have hfactor : ∀ l : Fin e₂, w q + (C0 (z l) : RatFunc K) =
        ((C0 (z (blk q) + z l) + eps0 * C0 (y q) : Reg0 K) : RatFunc K) := fun l => by
      simp only [w, wR, Subring.coe_add, Subring.coe_mul, C0_val, map_add]; ring
    have hsame_z : ∀ l : Fin e₂, blk q = l →
        w q + (C0 (z l) : RatFunc K) = (eps0 (K := K) : RatFunc K) * C0 (y q) := fun l hbl => by
      rw [hfactor l, hbl, char2_add_self]
      simp only [Subring.coe_add, Subring.coe_mul, C0_val, map_zero, zero_add]
    have he : (eps0 (K := K) : RatFunc K) ≠ 0 := eps0_ne_zero
    unfold hlTermReg
    by_cases hbk : blk q = k
    · rw [dif_pos hbk, hsame_z k hbk, mul_pow]
      simp only [Subring.coe_mul, Subring.coe_pow, SubmonoidClass.coe_finsetProd, hepsSLag_val]
      have hprod_eq : (∏ l ∈ Finset.univ.erase k, ((C0 (z k + z l) + eps0 * C0 (y q) : Reg0 K) : RatFunc K) ^ s) =
          ∏ l ∈ Finset.univ.erase k, (w q + C0 (z l)) ^ s :=
        Finset.prod_congr rfl fun l _ => by rw [hfactor l, hbk]
      rw [hprod_eq]
      have ha_le : a.1 ≤ s := le_of_lt a.2
      have hpow : (eps0 (K := K) : RatFunc K) ^ (s - a.1) * (eps0 (K := K) : RatFunc K) ^ a.1 =
          (eps0 (K := K) : RatFunc K) ^ s := by rw [← pow_add, Nat.sub_add_cancel ha_le]
      calc
        ((eps0 (K := K) : RatFunc K) ^ s * lagWt w q) * (∏ l ∈ Finset.univ.erase k, (w q + C0 (z l)) ^ s) *
          (C0 (y q) : RatFunc K) ^ a.1
          = ((eps0 (K := K) : RatFunc K) ^ (s - a.1) * (eps0 (K := K) : RatFunc K) ^ a.1) * lagWt w q *
              (∏ l ∈ Finset.univ.erase k, (w q + C0 (z l)) ^ s) * (C0 (y q) : RatFunc K) ^ a.1 := by rw [hpow]
        _ = _ := by ring
    · rw [dif_neg hbk]
      have hmem : blk q ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hbk, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hmem, hsame_z (blk q) rfl, mul_pow, hfactor k]
      simp only [Subring.coe_mul, Subring.coe_pow, SubmonoidClass.coe_finsetProd, hepsSLag_val]
      have hprod_eq : (∏ l ∈ (Finset.univ.erase k).erase (blk q),
            ((C0 (z (blk q) + z l) + eps0 * C0 (y q) : Reg0 K) : RatFunc K) ^ s) =
          ∏ l ∈ (Finset.univ.erase k).erase (blk q), (w q + C0 (z l)) ^ s :=
        Finset.prod_congr rfl fun l _ => by rw [hfactor l]
      rw [hprod_eq]
      ring
  -- Assemble `A_hl : Matrix (Fin (s * e₂)) (Fin (s * e₂)) (Reg0 K)`!
  let A_hl : Matrix (Fin (s * e₂)) (Fin (s * e₂)) (Reg0 K) := Matrix.of fun row col =>
    let ak := finProdFinEquiv.symm row
    let cm := finProdFinEquiv.symm col
    ∑ q : R₀, C0 (tourEntry (K := K) (E cm.1 q.1)) * hlTermReg ak.1 ak.2 q * wR q ^ cm.2.1
  have hscaled : U * HmatSq w e₂ (fun c q => E c q.1) * 1 = A_hl.map (Reg0 K).subtype := by
    rw [Matrix.mul_one]
    ext row col
    simp only [Matrix.mul_apply, Matrix.map_apply, A_hl, Matrix.of_apply, U, HmatSq, Hmat,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
    rw [map_sum]
    set ak := finProdFinEquiv.symm row
    set cm := finProdFinEquiv.symm col
    have hteC : ∀ q : R₀, (C0 (tourEntry (K := K) (E cm.1 q.1)) : RatFunc K) =
        tourEntry (K := RatFunc K) (E cm.1 q.1) := fun q => by rw [C0_val, tourEntry_map]
    calc
      (∑ i : Fin (s * e₂),
          ((eps0 (K := K) : RatFunc K) ^ (s - ak.1.1) * C0 ((hlPoly ak.1 ak.2).coeff i.1)) *
            (∑ q : R₀, tourEntry (K := RatFunc K) (E cm.1 q.1) * lagWt w q * w q ^ (i.1 + cm.2.1)))
        = ∑ q : R₀, tourEntry (K := RatFunc K) (E cm.1 q.1) *
            ((eps0 (K := K) : RatFunc K) ^ (s - ak.1.1) * lagWt w q *
              (∑ i : Fin (s * e₂), (C0 ((hlPoly ak.1 ak.2).coeff i.1) : RatFunc K) * w q ^ i.1)) *
            w q ^ cm.2.1 := by
          have hL1 : ∀ i : Fin (s * e₂),
              ((eps0 (K := K) : RatFunc K) ^ (s - ak.1.1) * C0 ((hlPoly ak.1 ak.2).coeff i.1)) *
                (∑ q : R₀, tourEntry (K := RatFunc K) (E cm.1 q.1) * lagWt w q * w q ^ (i.1 + cm.2.1)) =
              ∑ q : R₀, ((eps0 (K := K) : RatFunc K) ^ (s - ak.1.1) * C0 ((hlPoly ak.1 ak.2).coeff i.1)) *
                (tourEntry (K := RatFunc K) (E cm.1 q.1) * lagWt w q * w q ^ (i.1 + cm.2.1)) :=
            fun i => Finset.mul_sum _ _ _
          simp_rw [hL1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          symm
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
      _ = _ := by
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [map_mul, map_pow, Subring.coe_subtype]
          rw [← hhlTerm_val ak.1 ak.2 q, hteC q]
  -- Evaluate `A_hl.map eval0` and factor as `BlockDiag(A_k • H_k) * (I_s ⊗ Vandermonde(z))`!
  let Ak : Fin e₂ → K := fun k => (∏ l ∈ Finset.univ.erase k, (z k + z l))⁻¹
  have hAk_ne : ∀ k : Fin e₂, Ak k ≠ 0 := fun k =>
    inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun l hl => by
      rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hl).1 (hz_inj h.symm))
  let Hk : Fin e₂ → Matrix (Fin s) (Fin s) K := fun k =>
    Matrix.of fun a c => ∑ q : {v : R // v ∈ B k},
      tourEntry (K := K) (E c q.1) * lagWt (yBk k) q * (yBk k q) ^ a.1
  have hHk_det_ne : ∀ k : Fin e₂, (Hk k).det ≠ 0 := fun k => by
    -- `Hk k` equals `HmatSq (yBk k) 1 (fun c q => E c q.1)` reindexed by `finCongr (mul_one s)`!
    let e1s : Fin (s * 1) ≃ Fin s := finCongr (mul_one s)
    have heq : (Hk k).reindex e1s.symm e1s.symm = HmatSq (yBk k) 1 (fun c q => E c q.1) := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Hk, HmatSq, Hmat,
        Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply]
      have hi : (e1s i).1 = i.1 := rfl
      have hj1 : (finProdFinEquiv.symm j).1 = e1s j := by apply Fin.ext; change j.1 / 1 = j.1; exact Nat.div_one j.1
      have hj2 : (finProdFinEquiv.symm j).2.1 = 0 := by omega
      rw [hi, hj1, hj2, add_zero]
    have hne := hHk_ne k
    rw [← heq, Matrix.det_reindex_self] at hne
    exact hne
  let BD : Matrix (Fin s × Fin e₂) (Fin s × Fin e₂) K := Matrix.blockDiagonal (fun k => Ak k • Hk k)
  let KV : Matrix (Fin s × Fin e₂) (Fin s × Fin e₂) K :=
    (Matrix.blockDiagonal (fun _ : Fin s => Matrix.vandermonde z)).reindex
      (Equiv.prodComm (Fin e₂) (Fin s)) (Equiv.prodComm (Fin e₂) (Fin s))
  have hA_eval0 : A_hl.map eval0 = (BD * KV).reindex finProdFinEquiv finProdFinEquiv := by
    ext row col
    simp only [Matrix.map_apply, A_hl, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.mul_apply, map_sum, map_mul, map_pow, eval0_C0]
    set ak := finProdFinEquiv.symm row
    set cm := finProdFinEquiv.symm col
    -- Compute RHS = `Ak ak.2 * Hk ak.2 ak.1 cm.1 * z ak.2 ^ cm.2.1`!
    have hRHS : (∑ x : Fin s × Fin e₂, BD ak x * KV x cm) =
        Ak ak.2 * Hk ak.2 ak.1 cm.1 * z ak.2 ^ cm.2.1 := by
      rw [Finset.sum_eq_single (cm.1, ak.2)]
      · simp [BD, KV, Matrix.blockDiagonal_apply, Matrix.vandermonde_apply]
      · intro x _ hne
        simp only [BD, KV, Matrix.blockDiagonal_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.prodComm_symm, Equiv.prodComm_apply]
        by_cases h1 : ak.2 = x.2
        · by_cases h2 : x.1 = cm.1
          · exact absurd (by ext <;> simp [h1, h2]) hne
          · simp [h1, h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hRHS]
    -- Compute LHS: only `blk q = ak.2` survives at `eval0`!
    have hterm0 : ∀ (q : R₀) (hbk : blk q = ak.2), eval0 (hlTermReg ak.1 ak.2 q) =
        Ak ak.2 * lagWt (yBk ak.2) ⟨q.1, hbk ▸ hblk_mem q⟩ * y q ^ ak.1.1 := fun q hbk => by
      unfold hlTermReg
      rw [dif_pos hbk]
      simp only [map_mul, map_pow, map_prod, eval0_C0, epsSLag, eval0_invReg0, hdiff_eval q,
        map_add, eval0_eps0, zero_mul, add_zero]
      have hprod_cancel : (∏ l ∈ Finset.univ.erase (blk q), (z (blk q) + z l) ^ (s + 1))⁻¹ *
          (∏ l ∈ Finset.univ.erase ak.2, (z ak.2 + z l) ^ s) = Ak ak.2 := by
        rw [hbk]
        have hne_p : (∏ l ∈ Finset.univ.erase ak.2, (z ak.2 + z l) ^ s) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl => pow_ne_zero s (by
            rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hl).1 (hz_inj h.symm))
        have hsplit : (∏ l ∈ Finset.univ.erase ak.2, (z ak.2 + z l) ^ (s + 1)) =
            (∏ l ∈ Finset.univ.erase ak.2, (z ak.2 + z l)) *
            (∏ l ∈ Finset.univ.erase ak.2, (z ak.2 + z l) ^ s) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun l _ => by rw [pow_succ, mul_comm]
        rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ hne_p, mul_one]
      have hlag_eq : lagWt (yBk (blk q)) ⟨q.1, hblk_mem q⟩ =
          lagWt (yBk ak.2) ⟨q.1, hbk ▸ hblk_mem q⟩ := by
        have hgen : ∀ (k' : Fin e₂) (hk' : blk q = k'),
            lagWt (yBk (blk q)) ⟨q.1, hblk_mem q⟩ = lagWt (yBk k') ⟨q.1, hk' ▸ hblk_mem q⟩ := by
          intro k' hk'; subst hk'; rfl
        exact hgen ak.2 hbk
      rw [hlag_eq]
      calc
        lagWt (yBk ak.2) ⟨q.1, hbk ▸ hblk_mem q⟩ *
            (∏ l ∈ Finset.univ.erase (blk q), (z (blk q) + z l) ^ (s + 1))⁻¹ *
            (∏ l ∈ Finset.univ.erase ak.2, (z ak.2 + z l) ^ s) * y q ^ ak.1.1
          = lagWt (yBk ak.2) ⟨q.1, hbk ▸ hblk_mem q⟩ *
              ((∏ l ∈ Finset.univ.erase (blk q), (z (blk q) + z l) ^ (s + 1))⁻¹ *
                (∏ l ∈ Finset.univ.erase ak.2, (z ak.2 + z l) ^ s)) * y q ^ ak.1.1 := by ring
        _ = _ := by rw [hprod_cancel]; ring
    rw [← Finset.sum_filter_of_ne (p := fun q : R₀ => blk q = ak.2) (fun q _ hne => by
      by_contra hbk
      have h0 : eval0 (hlTermReg ak.1 ak.2 q) = 0 := by
        unfold hlTermReg; rw [dif_neg hbk]
        have hpos : s - ak.1.1 ≠ 0 := by have := ak.1.2; omega
        simp [zero_pow hpos]
      exact hne (by rw [h0]; ring))]
    simp only [Hk, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij (fun q hq => ⟨q.1, (Finset.mem_filter.mp hq).2 ▸ hblk_mem q⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : {v : R // v ∈ B ak.2} => x.1) h))
      (fun q _ => ⟨⟨q.1, ⟨ak.2, q.2⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk_eq _ _ q.2⟩, rfl⟩)
      (fun q hq => by
        have hbk : blk q = ak.2 := (Finset.mem_filter.mp hq).2
        have hw_ev : eval0 (wR q) = z ak.2 := by simp [wR, hbk]
        rw [hw_ev, hterm0 q hbk]; dsimp only [yBk]; ring)
  have hA_det0 : (A_hl.map eval0).det ≠ 0 := by
    rw [hA_eval0, Matrix.det_reindex_self, Matrix.det_mul]
    have hBD_ne : BD.det ≠ 0 := by
      simp only [BD, Matrix.det_blockDiagonal, Matrix.det_smul]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => mul_ne_zero (pow_ne_zero _ (hAk_ne k)) (hHk_det_ne k)
    have hKV_ne : KV.det ≠ 0 := by
      simp only [KV, Matrix.det_reindex_self, Matrix.det_blockDiagonal, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hlt : i < j := (Finset.mem_Ioi.mp hj)
      exact sub_ne_zero.mpr fun h => ne_of_lt hlt (hz_inj h.symm)
    exact mul_ne_zero hBD_ne hKV_ne
  exact det_ne_zero_of_scaled_reg0 (HmatSq w e₂ (fun c q => E c q.1)) U 1 A_hl hscaled hA_det0

/-- Fast O(1) `CharP 2` instance on `GenField N (ZMod 2)` via `genBaseHom`. -/
lemma charP_genField_zmod2 (N : ℕ) : CharP (GenField N (ZMod 2)) 2 :=
  (RingHom.charP_iff_charP (genBaseHom N (ZMod 2)) 2).mp inferInstance

/-- `HmatSq` is independent of the choice of `Fintype` instance (avoids `whnf` comparing `Subtype.fintype` vs `Finset.fintypeCoeSort`). -/
lemma HmatSq_fintype_congr {R K : Type*} [DecidableEq R] [Field K]
    (inst1 inst2 : Fintype R) (w : R → K) {s : ℕ} (e₂ : ℕ) (E : Fin s → R → ZMod 2) :
    @HmatSq R K inst1 _ _ w s e₂ E = @HmatSq R K inst2 _ _ w s e₂ E := by
  have h : inst1 = inst2 := Subsingleton.elim inst1 inst2
  subst h; rfl

/-- **Theorem 1.6 Step 1b (Exact-Union Instantiation over `GenField N (ZMod 2)`):** -/
theorem det_HmatSq_exact_bases_gen {R : Type} [Fintype R] [DecidableEq R]
    {s e₂ N : ℕ} (hs : 1 ≤ s) (he₂ : 1 ≤ e₂) (hN : (s + 1) * e₂ + e₂ = N)
    (E : Fin s → R → ZMod 2) (B : Fin e₂ → Finset R)
    (hdisj : Pairwise (fun k l => Disjoint (B k) (B l)))
    (hcardB : ∀ k : Fin e₂, (B k).card = s + 1)
    (hbasis : ∀ k : Fin e₂, AffColIndep (fun c (q : {v : R // v ∈ B k}) => E c q.1)) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : {v : R // ∃ k : Fin e₂, v ∈ B k} → K),
      Function.Injective w ∧ (HmatSq w e₂ (fun c q => E c q.1)).det ≠ 0 := by
  have hcardR0 : Fintype.card {v : R // ∃ k : Fin e₂, v ∈ B k} = (s + 1) * e₂ := by
    have heq : Fintype.card {v : R // ∃ k : Fin e₂, v ∈ B k} = (Finset.univ.biUnion B).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    rw [heq, Finset.card_biUnion (fun k _ l _ hne => hdisj hne)]
    simp [hcardB, mul_comm]
  let eR0 : {v : R // ∃ k : Fin e₂, v ∈ B k} ≃ Fin ((s + 1) * e₂) :=
    (Fintype.equivFin _).trans (finCongr hcardR0)
  let ιR0 : {v : R // ∃ k : Fin e₂, v ∈ B k} ↪ Fin N :=
    ⟨fun q => ⟨(eR0 q).1, by omega⟩, fun q₁ q₂ h =>
      eR0.injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  let ιZ : Fin e₂ ↪ Fin N :=
    ⟨fun k => ⟨(s + 1) * e₂ + k.1, by omega⟩, fun k₁ k₂ h =>
      Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  let yG : {v : R // ∃ k : Fin e₂, v ∈ B k} → GenField N (ZMod 2) :=
    fun q => genNodes N (ZMod 2) (ιR0 q)
  let zG : Fin e₂ → GenField N (ZMod 2) :=
    fun k => genNodes N (ZMod 2) (ιZ k)
  have hy_inj : Function.Injective yG := (genNodes_injective N (ZMod 2)).comp ιR0.injective
  have hz_inj : Function.Injective zG := (genNodes_injective N (ZMod 2)).comp ιZ.injective
  have hHk_ne : ∀ k : Fin e₂,
      (@HmatSq {v : R // v ∈ B k} (GenField N (ZMod 2)) (Finset.fintypeCoeSort (B k)) _ _
        (fun q : {v : R // v ∈ B k} => yG ⟨q.1, ⟨k, q.2⟩⟩) s 1 (fun c q => E c q.1)).det ≠ 0 := fun k => by
    have hcard_k : s + 1 ≤ @Fintype.card {v : R // v ∈ B k} (Finset.fintypeCoeSort (B k)) := by
      have := hcardB k; rw [Fintype.card_coe]; omega
    have hwit := @det_WtildeE_ne_zero s hs {v : R // v ∈ B k} (Finset.fintypeCoeSort (B k)) _ hcard_k
      (fun c q => E c q.1) (hbasis k)
    let ι_k : {v : R // v ∈ B k} ↪ Fin N :=
      ⟨fun q => ιR0 ⟨q.1, ⟨k, q.2⟩⟩, fun q₁ q₂ h =>
        Subtype.ext (congrArg (fun x : {v : R // ∃ k : Fin e₂, v ∈ B k} => x.1) (ιR0.injective h))⟩
    have hne := @HmatSq_embed_genField {v : R // v ∈ B k} (Finset.fintypeCoeSort (B k)) _ s 1
      (fun c q => E c q.1) hwit N ι_k
    have hfun : (fun q : {v : R // v ∈ B k} => genNodes N (ZMod 2) (ι_k q)) =
        (fun q : {v : R // v ∈ B k} => yG ⟨q.1, ⟨k, q.2⟩⟩) := rfl
    rw [hfun] at hne
    exact hne
  exact @det_HmatSq_exact_bases_of_field R (GenField N (ZMod 2)) _ _ inferInstance
    (charP_genField_zmod2 N) s e₂ he₂ E B hdisj hcardB yG hy_inj zG hz_inj (fun k => by
      have h := hHk_ne k
      rwa [HmatSq_fintype_congr (Finset.fintypeCoeSort (B k)) _] at h)

theorem det_HmatSq_exact_bases {R : Type} [Fintype R] [DecidableEq R]
    {s e₂ : ℕ} (hs : 1 ≤ s) (he₂ : 1 ≤ e₂) (E : Fin s → R → ZMod 2)
    (B : Fin e₂ → Finset R)
    (hdisj : Pairwise (fun k l => Disjoint (B k) (B l)))
    (hcardB : ∀ k : Fin e₂, (B k).card = s + 1)
    (hbasis : ∀ k : Fin e₂, AffColIndep (fun c (q : {v : R // v ∈ B k}) => E c q.1)) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : {v : R // ∃ k : Fin e₂, v ∈ B k} → K),
      Function.Injective w ∧ (HmatSq w e₂ (fun c q => E c q.1)).det ≠ 0 :=
  det_HmatSq_exact_bases_gen hs he₂ rfl E B hdisj hcardB hbasis

/-- **Theorem 1.6 Sufficiency (`det_HmatSq_ne_zero_of_disjoint_bases`):**
If `s ≥ 1`, `e₂ ≥ 1`, and `R` contains `e₂` pairwise disjoint `(s + 1)`-subsets `B : Fin e₂ → Finset R`
such that `[E|_{B k} | 1_{B k}]` is linearly independent over `ZMod 2` for every `k : Fin e₂`,
then there exists a char-2 field `K : Type` and injective `w : R → K` with `(HmatSq w e₂ E).det ≠ 0`! -/
theorem det_HmatSq_ne_zero_of_disjoint_bases {R : Type} [Fintype R] [DecidableEq R]
  {s e₂ : ℕ} (hs : 1 ≤ s) (he₂ : 1 ≤ e₂) (E : Fin s → R → ZMod 2)
  (B : Fin e₂ → Finset R)
  (hdisj : Pairwise (fun k l => Disjoint (B k) (B l)))
  (hcardB : ∀ k : Fin e₂, (B k).card = s + 1)
  (hbasis : ∀ k : Fin e₂, AffColIndep (fun c (q : {v : R // v ∈ B k}) => E c q.1)) :
  ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : R → K),
    Function.Injective w ∧ (HmatSq w e₂ E).det ≠ 0 := by
  let R₀ := {v : R // ∃ k : Fin e₂, v ∈ B k}
  have hR0_exact := det_HmatSq_exact_bases hs he₂ E B hdisj hcardB hbasis
  -- Inductively add back the extra vertices `R \ R₀` via `HmatSq_drop_vertex`!
  have hcardR0 : Fintype.card R₀ = (s + 1) * e₂ := by
    have heq : Fintype.card R₀ = (Finset.univ.biUnion B).card := by
      rw [Fintype.card_subtype]
      congr 1; ext v; simp
    rw [heq, Finset.card_biUnion (fun k _ l _ hne => hdisj hne)]
    simp [hcardB, mul_comm]
  -- Prove by induction on `k := Fintype.card R - Fintype.card R₀` for any intermediate superset `S : Finset R` containing `R₀`!
  let S0 : Finset R := Finset.univ.biUnion B
  have hS0_card : S0.card = (s + 1) * e₂ := by
    rw [Finset.card_biUnion (fun k _ l _ hne => hdisj hne)]; simp [hcardB, mul_comm]
  have hstep : ∀ (n : ℕ) (S : Finset R), S0 ⊆ S → S.card = (s + 1) * e₂ + n →
      ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : {v : R // v ∈ S} → K),
        Function.Injective w ∧ (HmatSq w e₂ (fun c q => E c q.1)).det ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro S hsub hSc
      have hSeq : S = S0 := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      subst hSeq
      rcases hR0_exact with ⟨K, _, _, w, hw, hdet⟩
      let eS : {v : R // v ∈ S0} ≃ R₀ :=
        { toFun := fun q => ⟨q.1, by rcases Finset.mem_biUnion.mp q.2 with ⟨k, _, hk⟩; exact ⟨k, hk⟩⟩
          invFun := fun q => ⟨q.1, by rcases q.2 with ⟨k, hk⟩; exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine ⟨K, inferInstance, inferInstance, w ∘ eS, hw.comp eS.injective, ?_⟩
      have hEq : HmatSq (w ∘ eS) e₂ (fun c q => E c q.1) = HmatSq w e₂ (fun c q => E c q.1) := by
        ext i j
        simp only [HmatSq, Hmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
          Equiv.refl_apply, Matrix.of_apply]
        rw [← Equiv.sum_comp eS]
        refine Finset.sum_congr rfl fun q _ => by rw [lagWt_reindex]; rfl
      rwa [hEq]
    | succ n' ih =>
      intro S hsub hSc
      have hne : (S \ S0).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega)
      rcases hne with ⟨p, hp⟩
      have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
      have hpS0 : p ∉ S0 := (Finset.mem_sdiff.mp hp).2
      let S' := S.erase p
      have hsub' : S0 ⊆ S' := fun v hv => Finset.mem_erase.mpr ⟨fun h => hpS0 (h ▸ hv), hsub hv⟩
      have hSc' : S'.card = (s + 1) * e₂ + n' := by rw [Finset.card_erase_of_mem hpS]; omega
      rcases ih S' hsub' hSc' with ⟨K, _, _, w0, hw0, hdet0⟩
      let eSub : {q : {v : R // v ∈ S} // q ≠ ⟨p, hpS⟩} ≃ {v : R // v ∈ S'} :=
        { toFun := fun q => ⟨q.1.1, Finset.mem_erase.mpr ⟨fun h => q.2 (Subtype.ext h), q.1.2⟩⟩
          invFun := fun q => ⟨⟨q.1, (Finset.mem_erase.mp q.2).2⟩, fun h => (Finset.mem_erase.mp q.2).1 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hdet0' : (HmatSq (w0 ∘ eSub) e₂ (fun c q => E c q.1.1)).det ≠ 0 := by
        have hEq : HmatSq (w0 ∘ eSub) e₂ (fun c q => E c q.1.1) = HmatSq w0 e₂ (fun c q => E c q.1) := by
          ext i j
          simp only [HmatSq, Hmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
            Equiv.refl_apply, Matrix.of_apply]
          rw [← Equiv.sum_comp eSub]
          refine Finset.sum_congr rfl fun q _ => by rw [lagWt_reindex]; rfl
        rwa [hEq]
      have hcard_gt : (s + 1) * e₂ < Fintype.card {v : R // v ∈ S} := by rw [Fintype.card_coe]; omega
      rcases HmatSq_drop_vertex hcard_gt ⟨p, hpS⟩ (fun c q => E c q.1) (w0 ∘ eSub) (hw0.comp eSub.injective) hdet0' with
        ⟨w, hw, hdet⟩
      exact ⟨RatFunc K, inferInstance, inferInstance, w, hw, hdet⟩
  have hS0_le : (s + 1) * e₂ ≤ Fintype.card R := by
    rw [← hS0_card]; exact Finset.card_le_univ S0
  rcases hstep (Fintype.card R - (s + 1) * e₂) Finset.univ (Finset.subset_univ _) (by simp; omega) with
    ⟨K, _, _, wU, hwU, hdetU⟩
  let eU : R ≃ {v : R // v ∈ (Finset.univ : Finset R)} :=
    { toFun := fun v => ⟨v, Finset.mem_univ v⟩, invFun := Subtype.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine ⟨K, inferInstance, inferInstance, wU ∘ eU, hwU.comp eU.injective, ?_⟩
  have hEq : HmatSq (wU ∘ eU) e₂ E = HmatSq wU e₂ (fun c q => E c q.1) := by
    ext i j
    simp only [HmatSq, Hmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp eU]
    refine Finset.sum_congr rfl fun q _ => by rw [lagWt_reindex]; rfl
  rwa [hEq]

/-- **Theorem 1.6 Algebraic Necessity (`det_HmatSq_eq_zero_of_rank_obstruction`):**
If `|R| ≥ (s + 1) * e₂` and there exists a nonempty subset `Kset ⊆ R` with
`d` linearly independent affine vectors `v_1, ..., v_d ∈ ker([E|_{Kset} | 1_{Kset}])` (`d * e₂ > |R \ Kset|`),
then `(HmatSq w e₂ E).det = 0` for EVERY injective `w : R → K` in EVERY char-2 field `K`! -/
theorem det_HmatSq_eq_zero_of_rank_obstruction {R K : Type*} [Fintype R] [DecidableEq R]
    [Field K] [CharP K 2] {s e₂ d : ℕ} (hcard : (s + 1) * e₂ ≤ Fintype.card R)
    (w : R → K) (hw : Function.Injective w) (E : Fin s → R → ZMod 2)
    (Kset : Finset R)
    (v : Fin d → (Fin s → ZMod 2)) (α : Fin d → ZMod 2)
    (hv_indep : LinearIndependent (ZMod 2) v)
    (hv_van : ∀ (t : Fin d) (q : R), q ∈ Kset → (∑ c : Fin s, v t c * E c q) + α t = 0)
    (hobstr : (Finset.univ \ Kset).card < d * e₂) :
    (HmatSq w e₂ E).det = 0 := by
  -- Build the `(Fin (s * e₂)) × (Fin d × Fin e₂)` map `T` sending `(t, sh) ↦ ∑ c, tourEntry (v t c) * col(c, sh)`!
  -- Show: (1) `T` is injective as a map `(Fin d × Fin e₂ → K) → (Fin (s * e₂) → K)` (by `hv_indep`),
  -- (2) `HmatSq *ᵥ (T u)` lies in the `≤ |R \ Kset|`-dim span `{i ↦ lagWt w q * w q^i : q ∈ R \ Kset}`!
  -- By dimension count `|R \ Kset| < d * e₂`, `∃ u ≠ 0` with `HmatSq *ᵥ (T u) = 0`, and `T u ≠ 0`, so `det = 0`!
  let J : Finset R := Finset.univ \ Kset
  -- Step 1: Extend `v : Fin d → (Fin s → ZMod 2)` (linearly independent over `ZMod 2`) to `K`-linear independence of `vK`!
  let vK : Fin d → (Fin s → K) := fun t c => tourEntry (K := K) (v t c)
  -- Since `v` is linearly independent over `ZMod 2`, its `d × s` matrix has a right inverse `Rinv : Matrix (Fin s) (Fin d) (ZMod 2)`
  -- (i.e. `∑ c, v t c * Rinv c t' = δ_{t, t'}`), which maps directly to `K`!
  have hleft_inv : ∃ Rinv : Fin s → Fin d → ZMod 2,
      ∀ t t' : Fin d, (∑ c : Fin s, v t c * Rinv c t') = if t = t' then 1 else 0 := by
    let f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) :=
      { toFun := fun a c => ∑ t : Fin d, a t * v t c
        map_add' := fun a b => by funext c; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r a => by funext c; simp [mul_assoc, Finset.mul_sum] }
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have h0 : ∑ t : Fin d, a t • v t = 0 := by
        funext c; have := congrFun ha c; simpa [f] using this
      funext t
      exact Fintype.linearIndependent_iff.mp hv_indep a h0 t
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf_inj)
    refine ⟨fun c t' => g (Pi.single c 1) t', fun t t' => ?_⟩
    have h1 := congrFun (LinearMap.congr_fun hg (Pi.single t 1)) t'
    have hft : f (Pi.single t 1) = ∑ c : Fin s, v t c • Pi.single c (1 : ZMod 2) := by
      funext c; simp [f, Pi.single_apply]
    rw [LinearMap.comp_apply, LinearMap.id_apply, hft, map_sum] at h1
    simp only [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply] at h1
    simpa [eq_comm] using h1
  rcases hleft_inv with ⟨Rinv, hRinv⟩
  -- Define linear map `Φ : (Fin d × Fin e₂ → K) →ₗ[K] (Fin (s * e₂) → K)` embedding `u` into column weights:
  let Φ : (Fin d × Fin e₂ → K) →ₗ[K] (Fin (s * e₂) → K) :=
    { toFun := fun u j =>
        let cm := finProdFinEquiv.symm j
        ∑ t : Fin d, u (t, cm.2) * vK t cm.1
      map_add' := fun a b => by funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by funext j; simp [mul_assoc, Finset.mul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    funext ⟨t', sh⟩
    have h0 : ∑ c : Fin s, Φ u (finProdFinEquiv (c, sh)) * tourEntry (K := K) (Rinv c t') = 0 := by
      rw [hu]; simp
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply] at h0
    have hcalc : (∑ c : Fin s, (∑ t : Fin d, u (t, sh) * vK t c) * tourEntry (K := K) (Rinv c t')) =
        u (t', sh) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      have hterm : ∀ t : Fin d,
          (∑ c : Fin s, u (t, sh) * vK t c * tourEntry (K := K) (Rinv c t')) =
            if t = t' then u (t', sh) else 0 := fun t => by
        have hsum : (∑ c : Fin s, vK t c * tourEntry (K := K) (Rinv c t')) = if t = t' then 1 else 0 := by
          simp only [vK, ← tourEntry_mul, ← tourEntry_sum, hRinv t t']
          split_ifs <;> simp [tourEntry]
        calc
          (∑ c : Fin s, u (t, sh) * vK t c * tourEntry (K := K) (Rinv c t'))
            = u (t, sh) * (∑ c : Fin s, vK t c * tourEntry (K := K) (Rinv c t')) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
          _ = if t = t' then u (t', sh) else 0 := by rw [hsum]; split_ifs with h <;> simp [h]
      simp_rw [hterm, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hcalc] at h0; exact h0
  -- Step 2: Factor `HmatSq *ᵥ (Φ u)` through `(J → K)`!
  let Ψ : (Fin d × Fin e₂ → K) →ₗ[K] ({q : R // q ∈ J} → K) :=
    { toFun := fun u q =>
        ∑ t : Fin d, ∑ sh : Fin e₂, u (t, sh) *
          tourEntry (K := K) ((∑ c : Fin s, v t c * E c q.1) + α t) * w q.1 ^ sh.1
      map_add' := fun a b => by
        funext q; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hfactor : ∀ u : Fin d × Fin e₂ → K, Ψ u = 0 → (HmatSq w e₂ E).mulVec (Φ u) = 0 := by
    intro u hΨ0
    funext i
    simp only [Matrix.mulVec, dotProduct, HmatSq, Hmat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    -- Show LHS = `∑ q : {q // q ∈ J}, lagWt w q.1 * w q.1 ^ i.1 * Ψ u q` = 0!
    have hL : (∑ c : Fin s, ∑ sh : Fin e₂,
          (∑ q : R, tourEntry (K := K) (E c q) * lagWt w q * w q ^ (i.1 + sh.1)) *
            (∑ t : Fin d, u (t, sh) * vK t c)) =
        ∑ q : R, lagWt w q * w q ^ i.1 *
          (∑ t : Fin d, ∑ sh : Fin e₂, u (t, sh) *
            tourEntry (K := K) ((∑ c : Fin s, v t c * E c q) + α t) * w q ^ sh.1) := by
      -- First add the `α t` Lagrange-zero terms (`i.1 + sh.1 + 1 < Fintype.card R`)!
      have hα_zero : ∀ (t : Fin d) (sh : Fin e₂),
          (∑ q : R, lagWt w q * w q ^ i.1 * (u (t, sh) * tourEntry (K := K) (α t) * w q ^ sh.1)) = 0 := fun t sh => by
        have hlt : i.1 + sh.1 + 1 < Fintype.card R := by
          have hi : i.1 < s * e₂ := i.2
          have hsh : sh.1 < e₂ := sh.2
          have hm : (s + 1) * e₂ = s * e₂ + e₂ := by ring
          omega
        calc
          (∑ q : R, lagWt w q * w q ^ i.1 * (u (t, sh) * tourEntry (K := K) (α t) * w q ^ sh.1))
            = (u (t, sh) * tourEntry (K := K) (α t)) * (∑ q : R, lagWt w q * w q ^ (i.1 + sh.1)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ => by rw [pow_add]; ring
          _ = 0 := by rw [lagWt_sum_pow_zero hw hlt, mul_zero]
      have hRHS_expand :
          (∑ q : R, lagWt w q * w q ^ i.1 *
            (∑ t : Fin d, ∑ sh : Fin e₂, u (t, sh) *
              tourEntry (K := K) ((∑ c : Fin s, v t c * E c q) + α t) * w q ^ sh.1)) =
          ∑ q : R, lagWt w q * w q ^ i.1 *
            (∑ t : Fin d, ∑ sh : Fin e₂, u (t, sh) *
              tourEntry (K := K) (∑ c : Fin s, v t c * E c q) * w q ^ sh.1) := by
        have hsplit : ∀ q : R,
            lagWt w q * w q ^ i.1 *
              (∑ t : Fin d, ∑ sh : Fin e₂, u (t, sh) *
                tourEntry (K := K) ((∑ c : Fin s, v t c * E c q) + α t) * w q ^ sh.1) =
            lagWt w q * w q ^ i.1 *
              (∑ t : Fin d, ∑ sh : Fin e₂, u (t, sh) *
                tourEntry (K := K) (∑ c : Fin s, v t c * E c q) * w q ^ sh.1) +
            ∑ t : Fin d, ∑ sh : Fin e₂, lagWt w q * w q ^ i.1 * (u (t, sh) * tourEntry (K := K) (α t) * w q ^ sh.1) := fun q => by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun sh _ => by rw [tourEntry_add]; ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hz : (∑ q : R, ∑ t : Fin d, ∑ sh : Fin e₂,
            lagWt w q * w q ^ i.1 * (u (t, sh) * tourEntry (K := K) (α t) * w q ^ sh.1)) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun sh _ => hα_zero t sh
        rw [hz, add_zero]
      rw [hRHS_expand]
      -- Now match the 4-fold sum over `(c, sh, q, t)` directly!
      calc
        (∑ c : Fin s, ∑ sh : Fin e₂,
            (∑ q : R, tourEntry (K := K) (E c q) * lagWt w q * w q ^ (i.1 + sh.1)) *
              (∑ t : Fin d, u (t, sh) * vK t c))
          = ∑ c : Fin s, ∑ sh : Fin e₂, ∑ q : R, ∑ t : Fin d,
              lagWt w q * w q ^ i.1 * (u (t, sh) * (vK t c * tourEntry (K := K) (E c q)) * w q ^ sh.1) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun sh _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by rw [pow_add]; ring
        _ = ∑ q : R, ∑ t : Fin d, ∑ sh : Fin e₂, ∑ c : Fin s,
              lagWt w q * w q ^ i.1 * (u (t, sh) * (vK t c * tourEntry (K := K) (E c q)) * w q ^ sh.1) := by
            -- Swap `(c, sh)` and `(q, t)` cleanly:
            calc
              (∑ c, ∑ sh, ∑ q, ∑ t, lagWt w q * w q ^ i.1 * (u (t, sh) * (vK t c * tourEntry (K := K) (E c q)) * w q ^ sh.1))
                = ∑ c, ∑ q, ∑ t, ∑ sh, lagWt w q * w q ^ i.1 * (u (t, sh) * (vK t c * tourEntry (K := K) (E c q)) * w q ^ sh.1) := by
                  refine Finset.sum_congr rfl fun c _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
              _ = ∑ q, ∑ t, ∑ sh, ∑ c, lagWt w q * w q ^ i.1 * (u (t, sh) * (vK t c * tourEntry (K := K) (E c q)) * w q ^ sh.1) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun sh _ => ?_
            simp only [tourEntry_sum, tourEntry_mul, vK, Finset.mul_sum, Finset.sum_mul]
    rw [hL]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hqK : q ∈ Kset
    · have h0 : (∑ t : Fin d, ∑ sh : Fin e₂, u (t, sh) *
          tourEntry (K := K) ((∑ c : Fin s, v t c * E c q) + α t) * w q ^ sh.1) = 0 :=
        Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun sh _ => by
          rw [hv_van t q hqK, tourEntry_zero]; ring
      rw [h0, mul_zero]
    · have hqJ : q ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqK⟩
      have h0 := congrFun hΨ0 ⟨q, hqJ⟩
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
      rw [h0, mul_zero]
  -- Step 3: Since `finrank (Fin d × Fin e₂ → K) = d * e₂ > J.card = finrank ({q // q ∈ J} → K)`, `Ψ` has a nonzero kernel element!
  have hker_ne : ∃ u : Fin d × Fin e₂ → K, u ≠ 0 ∧ Ψ u = 0 := by
    by_contra hall
    push Not at hall
    have hΨ_inj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).mpr fun u hu => by
      by_contra hne; exact hall u hne hu
    have hle := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hle
    dsimp only [J] at hle
    omega
  rcases hker_ne with ⟨u, hu_ne, hΨ0⟩
  have hΦ_ne : Φ u ≠ 0 := fun h0 => hu_ne (hΦ_inj (h0.trans (map_zero Φ).symm))
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨Φ u, hΦ_ne, hfactor u hΨ0⟩

end Theorem16

/-! ### Section 5: Multi-Step Bordered Coalescing Iterator & Theorem 1.3 (All-`N`, `e₂ = 1`) -/

section Theorem13

open scoped Matrix

/-- In characteristic 2, `cornerBlock` only depends on `delta c₁ c₂` when `anchor c₁ ≠ anchor c₂`
(since `(w r + w r)^3 = 0` when `anchor c₁ = anchor c₂`). -/
lemma cornerBlock_congr_delta {V K : Type*} [Field K] [CharP K 2]
    (w : V → K) (e₂ k : ℕ) (anchor : Fin k → V) (delta₁ delta₂ : Fin k → Fin k → ZMod 2)
    (hdelta : ∀ c₁ c₂ : Fin k, anchor c₁ ≠ anchor c₂ → delta₁ c₁ c₂ = delta₂ c₁ c₂) :
    cornerBlock w e₂ k anchor delta₁ = cornerBlock w e₂ k anchor delta₂ := by
  ext cm₁ cm₂
  simp only [cornerBlock, Matrix.of_apply]
  by_cases h : anchor cm₁.1 = anchor cm₂.1
  · simp [h, char2_add_self]
  · rw [hdelta cm₁.1 cm₂.1 h]

/-- Transport `genBorderedMat` along a vertex bijection `e : V₁ ≃ V₂` and border-index bijection `σ : Fin k₁ ≃ Fin k₂`
preserves determinant in char 2! -/
lemma genBorderedMat_det_congr {V₁ V₂ K : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Field K] [CharP K 2]
    (L₁ : Tournament V₁) (L₂ : Tournament V₂) (e : V₁ ≃ V₂)
    (hL : ∀ u v : V₁, L₁.adj u v = L₂.adj (e u) (e v))
    (w₂ : V₂ → K) {d₁ d₂ e₂ k₁ k₂ : ℕ} (hd : d₁ = d₂) (σ : Fin k₁ ≃ Fin k₂)
    (anchor₁ : Fin k₁ → V₁) (anchor₂ : Fin k₂ → V₂)
    (hanc : ∀ c : Fin k₁, e (anchor₁ c) = anchor₂ (σ c))
    (ind₁ : Fin k₁ → V₁ → ZMod 2) (ind₂ : Fin k₂ → V₂ → ZMod 2)
    (hind : ∀ (c : Fin k₁) (q : V₁), ind₁ c q = ind₂ (σ c) (e q))
    (delta₁ : Fin k₁ → Fin k₁ → ZMod 2) (delta₂ : Fin k₂ → Fin k₂ → ZMod 2)
    (hdelta : ∀ c₁ c₂ : Fin k₁, anchor₁ c₁ ≠ anchor₁ c₂ → delta₁ c₁ c₂ = delta₂ (σ c₁) (σ c₂)) :
    (genBorderedMat L₁ (w₂ ∘ e) d₁ e₂ k₁ anchor₁ ind₁ delta₁).det =
      (genBorderedMat L₂ w₂ d₂ e₂ k₂ anchor₂ ind₂ delta₂).det := by
  subst hd
  let eIdx : ((Fin (d₁ + 1) × Fin e₂) ⊕ (Fin k₁ × Fin e₂)) ≃
             ((Fin (d₁ + 1) × Fin e₂) ⊕ (Fin k₂ × Fin e₂)) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr σ (Equiv.refl _))
  have hsub : genBorderedMat L₁ (w₂ ∘ e) d₁ e₂ k₁ anchor₁ ind₁ delta₁ =
      (genBorderedMat L₂ w₂ d₁ e₂ k₂ anchor₂ ind₂ delta₂).submatrix eIdx eIdx := by
    ext x y
    cases x with
    | inl ij =>
      cases y with
      | inl ij' =>
        simp only [genBorderedMat, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, eIdx,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, boxBlock, Matrix.of_apply]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun q _ => by
          rw [hL p q, lagWt_reindex e w₂ p, lagWt_reindex e w₂ q]; rfl
      | inr cm =>
        simp only [genBorderedMat, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, eIdx,
          Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, Equiv.prodCongr_apply,
          Prod.map_fst, Prod.map_snd, borderBlock, Matrix.of_apply]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun q _ => by
          rw [hind cm.1 q, lagWt_reindex e w₂ q]
          simp only [Function.comp_apply, hanc cm.1]
    | inr cm =>
      cases y with
      | inl ij' =>
        simp only [genBorderedMat, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.transpose_apply, eIdx, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, borderBlock, Matrix.of_apply]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun q _ => by
          rw [hind cm.1 q, lagWt_reindex e w₂ q]
          simp only [Function.comp_apply, hanc cm.1]
      | inr cm' =>
        simp only [genBorderedMat, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, eIdx,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
          Equiv.refl_apply, cornerBlock, Matrix.of_apply]
        by_cases h : anchor₁ cm.1 = anchor₁ cm'.1
        · have h2 : anchor₂ (σ cm.1) = anchor₂ (σ cm'.1) := by rw [← hanc cm.1, ← hanc cm'.1, h]
          simp [h, h2, char2_add_self]
        · rw [hdelta cm.1 cm'.1 h, Function.comp_apply, Function.comp_apply, hanc cm.1, hanc cm'.1]
  rw [hsub]
  exact Matrix.det_reindex_self eIdx.symm (genBorderedMat L₂ w₂ d₁ e₂ k₂ anchor₂ ind₂ delta₂)

/-- **Universal Multi-Step Bordered Coalescing Iterator (`genBordered_multi_coalesce_aux`):**
Coalesces `m` pairwise distinct vertices `a : Fin m → V` sequentially into targets `tgt : Fin m → V`
(disjoint from `range a` and `range anchor0`) in exact forward order `[0, ..., m-1]` prepended to `k`
existing borders! -/
theorem genBordered_multi_coalesce_aux :
    ∀ (m : ℕ) {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
      (L : Tournament V) (d_end e₂ : ℕ)
      (a tgt : Fin m → V) (_ha_inj : Function.Injective a) (hdisj : ∀ i j, a i ≠ tgt j)
      (anchor0 : Fin k → V) (hanc0 : ∀ i c, a i ≠ anchor0 c)
      (ind0 : Fin k → V → ZMod 2) (_hind0 : ∀ c, ind0 c (anchor0 c) = 0)
      (delta0 : Fin k → Fin k → ZMod 2),
      let V_rem := {v : V // ∀ i : Fin m, v ≠ a i}
      let L_rem := inducedTournament L (fun v => ∀ i : Fin m, v ≠ a i)
      let anchor_rem : Fin (m + k) → V_rem :=
        Fin.addCases (fun i => ⟨tgt i, fun j => (hdisj j i).symm⟩)
                     (fun c => ⟨anchor0 c, fun j => (hanc0 j c).symm⟩)
      let ind_rem : Fin (m + k) → V_rem → ZMod 2 :=
        Fin.addCases (fun i q => if q.1 = tgt i then 0 else L.adj q.1 (a i) + L.adj q.1 (tgt i))
                     (fun c q => ind0 c q.1)
      let delta_rem : Fin (m + k) → Fin (m + k) → ZMod 2 :=
        Fin.addCases
          (fun i₁ => Fin.addCases
            (fun i₂ => if tgt i₁ = tgt i₂ then 0 else
              L.adj (a i₁) (a i₂) + L.adj (a i₁) (tgt i₂) + L.adj (tgt i₁) (a i₂) + L.adj (tgt i₁) (tgt i₂))
            (fun c₂ => ind0 c₂ (a i₁) + ind0 c₂ (tgt i₁)))
          (fun c₁ => Fin.addCases
            (fun i₂ => ind0 c₁ (a i₂) + ind0 c₁ (tgt i₂))
            (fun c₂ => delta0 c₁ c₂))
      (∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w0 : V_rem → K),
        Function.Injective w0 ∧
        (genBorderedMat L_rem w0 d_end e₂ (m + k) anchor_rem ind_rem delta_rem).det ≠ 0) →
      ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : V → K),
        Function.Injective w ∧
        (genBorderedMat L w (d_end + m) e₂ k anchor0 ind0 delta0).det ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro k V _ _ L d_end e₂ a tgt _ hdisj anchor0 hanc0 ind0 _ delta0
    dsimp only
    intro hwit
    rcases hwit with ⟨K, _, _, w0, hw0, hdet0⟩
    let eV : V ≃ {v : V // ∀ i : Fin 0, v ≠ a i} :=
      { toFun := fun v => ⟨v, fun i => Fin.elim0 i⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨K, inferInstance, inferInstance, w0 ∘ eV, hw0.comp eV.injective, ?_⟩
    suffices hEq : (genBorderedMat L (w0 ∘ eV) (d_end + 0) e₂ k anchor0 ind0 delta0).det =
        (genBorderedMat (inducedTournament L (fun v => ∀ i : Fin 0, v ≠ a i)) w0 d_end e₂ (0 + k)
          (Fin.addCases (fun i => ⟨tgt i, fun j => (hdisj j i).symm⟩) (fun c => ⟨anchor0 c, fun j => (hanc0 j c).symm⟩))
          (Fin.addCases (fun i q => if q.1 = tgt i then 0 else L.adj q.1 (a i) + L.adj q.1 (tgt i)) (fun c q => ind0 c q.1))
          (Fin.addCases
            (fun i₁ => Fin.addCases
              (fun i₂ => if tgt i₁ = tgt i₂ then 0 else
                L.adj (a i₁) (a i₂) + L.adj (a i₁) (tgt i₂) + L.adj (tgt i₁) (a i₂) + L.adj (tgt i₁) (tgt i₂))
              (fun c₂ => ind0 c₂ (a i₁) + ind0 c₂ (tgt i₁)))
            (fun c₁ => Fin.addCases
              (fun i₂ => ind0 c₁ (a i₂) + ind0 c₁ (tgt i₂))
              (fun c₂ => delta0 c₁ c₂)))).det by
      rw [hEq]; exact hdet0
    refine genBorderedMat_det_congr L (inducedTournament L _) eV (fun _ _ => rfl) w0
      (by omega : d_end + 0 = d_end) (finCongr (Nat.zero_add k).symm)
      anchor0 _ (fun c => by
        have h : (finCongr (Nat.zero_add k).symm) c = Fin.natAdd 0 c := Fin.ext (by simp)
        rw [h, Fin.addCases_right]; rfl)
      ind0 _ (fun c q => by
        have h : (finCongr (Nat.zero_add k).symm) c = Fin.natAdd 0 c := Fin.ext (by simp)
        rw [h, Fin.addCases_right]; rfl)
      delta0 _ (fun c₁ c₂ _ => by
        have h1 : (finCongr (Nat.zero_add k).symm) c₁ = Fin.natAdd 0 c₁ := Fin.ext (by simp)
        have h2 : (finCongr (Nat.zero_add k).symm) c₂ = Fin.natAdd 0 c₂ := Fin.ext (by simp)
        rw [h1, h2, Fin.addCases_right, Fin.addCases_right])
  | succ m' ih =>
    intro k V _ _ L d_end e₂ a tgt ha_inj hdisj anchor0 hanc0 ind0 hind0 delta0
    dsimp only
    intro hwit
    -- Peel off `a_last := a (Fin.last m')` into `r_last := tgt (Fin.last m')` FIRST!
    let a_last : V := a (Fin.last m')
    let r_last : V := tgt (Fin.last m')
    have har : a_last ≠ r_last := hdisj (Fin.last m') (Fin.last m')
    let V' := {v : V // v ≠ a_last}
    let r' : V' := ⟨r_last, har.symm⟩
    let L' := inducedTournament L (fun v => v ≠ a_last)
    let a' : Fin m' → V' := fun i => ⟨a i.castSucc, fun h => by
      have := ha_inj h; exact Fin.castSucc_ne_last i this⟩
    let tgt' : Fin m' → V' := fun i => ⟨tgt i.castSucc, (hdisj (Fin.last m') i.castSucc).symm⟩
    have ha'_inj : Function.Injective a' := fun i j h =>
      Fin.castSucc_injective m' (ha_inj (congrArg Subtype.val h))
    have hdisj' : ∀ i j : Fin m', a' i ≠ tgt' j := fun i j h =>
      hdisj i.castSucc j.castSucc (congrArg Subtype.val h)
    let anchor0' : Fin (k + 1) → V' := Fin.cons r' (fun c => ⟨anchor0 c, (hanc0 (Fin.last m') c).symm⟩)
    have hanc0' : ∀ (i : Fin m') (c : Fin (k + 1)), a' i ≠ anchor0' c := fun i c => by
      refine Fin.cases ?_ (fun c₀ => ?_) c
      · intro h; exact hdisj i.castSucc (Fin.last m') (congrArg Subtype.val h)
      · intro h; exact hanc0 i.castSucc c₀ (congrArg Subtype.val h)
    let ind0' : Fin (k + 1) → V' → ZMod 2 :=
      Fin.cons (fun q => if q = r' then 0 else L.adj q.1 a_last + L.adj q.1 r_last)
               (fun c q => ind0 c q.1)
    have hind0' : ∀ c : Fin (k + 1), ind0' c (anchor0' c) = 0 := fun c => by
      refine Fin.cases ?_ (fun c₀ => ?_) c
      · simp [ind0', anchor0']
      · simpa [ind0', anchor0'] using hind0 c₀
    let delta0' : Fin (k + 1) → Fin (k + 1) → ZMod 2 :=
      Fin.cons (Fin.cons 0 (fun c => ind0 c a_last + ind0 c r_last))
               (fun c₁ => Fin.cons (ind0 c₁ a_last + ind0 c₁ r_last) (fun c₂ => delta0 c₁ c₂))
    -- Identify `{v : V' // ∀ i : Fin m', v ≠ a' i} ≃ {v : V // ∀ i : Fin (m' + 1), v ≠ a i}`
    -- and `Fin (m' + (k + 1)) ≃ Fin ((m' + 1) + k)` so we can transport `hwit` to the IH hypothesis!
    let eV' : {v : V' // ∀ i : Fin m', v ≠ a' i} ≃ {v : V // ∀ i : Fin (m' + 1), v ≠ a i} :=
      { toFun := fun v => ⟨v.1.1, fun i => by
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · exact v.1.2
          · intro h; exact v.2 i' (Subtype.ext h)⟩
        invFun := fun v => ⟨⟨v.1, v.2 (Fin.last m')⟩, fun i h => v.2 i.castSucc (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let σ : Fin (m' + (k + 1)) ≃ Fin ((m' + 1) + k) := finCongr (by omega)
    have hσ_left : ∀ i : Fin m', σ (Fin.castAdd (k + 1) i) = Fin.castAdd k i.castSucc :=
      fun i => Fin.ext (by simp [σ])
    have hσ_mid : σ (Fin.natAdd m' 0) = Fin.castAdd k (Fin.last m') :=
      Fin.ext (by simp [σ])
    have hσ_right : ∀ c : Fin k, σ (Fin.natAdd m' c.succ) = Fin.natAdd (m' + 1) c :=
      fun c => Fin.ext (by simp [σ]; omega)
    -- Helper: 4-vertex tournament cross-symmetry over `ZMod 2`!
    have h4symm : ∀ (x₁ y₁ x₂ y₂ : V), x₁ ≠ x₂ → x₁ ≠ y₂ → y₁ ≠ x₂ → y₁ ≠ y₂ →
        L.adj x₁ x₂ + L.adj x₁ y₂ + L.adj y₁ x₂ + L.adj y₁ y₂ =
        L.adj x₂ x₁ + L.adj x₂ y₁ + L.adj y₂ x₁ + L.adj y₂ y₁ := fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 => by
      have c1 := L.complete x₁ x₂ h1
      have c2 := L.complete x₁ y₂ h2
      have c3 := L.complete y₁ x₂ h3
      have c4 := L.complete y₁ y₂ h4
      have hsum : (L.adj x₁ x₂ + L.adj x₂ x₁) + (L.adj x₁ y₂ + L.adj y₂ x₁) +
          (L.adj y₁ x₂ + L.adj x₂ y₁) + (L.adj y₁ y₂ + L.adj y₂ y₁) = 0 := by
        rw [c1, c2, c3, c4]; decide
      rw [← add_zero (L.adj x₁ x₂ + L.adj x₁ y₂ + L.adj y₁ x₂ + L.adj y₁ y₂), ← hsum]
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc
        L.adj x₁ x₂ + L.adj x₁ y₂ + L.adj y₁ x₂ + L.adj y₁ y₂ +
            (L.adj x₁ x₂ + L.adj x₂ x₁ + (L.adj x₁ y₂ + L.adj y₂ x₁) +
              (L.adj y₁ x₂ + L.adj x₂ y₁) + (L.adj y₁ y₂ + L.adj y₂ y₁))
          = 2 * (L.adj x₁ x₂ + L.adj x₁ y₂ + L.adj y₁ x₂ + L.adj y₁ y₂) +
            (L.adj x₂ x₁ + L.adj x₂ y₁ + L.adj y₂ x₁ + L.adj y₂ y₁) := by ring
        _ = L.adj x₂ x₁ + L.adj x₂ y₁ + L.adj y₂ x₁ + L.adj y₂ y₁ := by rw [h2]; ring
    -- Transport `hwit` via `eV'` and `σ`:
    have hwit' : ∃ (K : Type) (_ : Field K) (_ : CharP K 2)
        (w0 : {v : V' // ∀ i : Fin m', v ≠ a' i} → K),
        Function.Injective w0 ∧
        (genBorderedMat (inducedTournament L' (fun v => ∀ i : Fin m', v ≠ a' i)) w0 d_end e₂ (m' + (k + 1))
          (Fin.addCases (fun i => ⟨tgt' i, fun j => (hdisj' j i).symm⟩)
                        (fun c => ⟨anchor0' c, fun j => (hanc0' j c).symm⟩))
          (Fin.addCases (fun i q => if q.1 = tgt' i then 0 else L'.adj q.1 (a' i) + L'.adj q.1 (tgt' i))
                        (fun c q => ind0' c q.1))
          (Fin.addCases
            (fun i₁ => Fin.addCases
              (fun i₂ => if tgt' i₁ = tgt' i₂ then 0 else
                L'.adj (a' i₁) (a' i₂) + L'.adj (a' i₁) (tgt' i₂) + L'.adj (tgt' i₁) (a' i₂) + L'.adj (tgt' i₁) (tgt' i₂))
              (fun c₂ => ind0' c₂ (a' i₁) + ind0' c₂ (tgt' i₁)))
            (fun c₁ => Fin.addCases
              (fun i₂ => ind0' c₁ (a' i₂) + ind0' c₁ (tgt' i₂))
              (fun c₂ => delta0' c₁ c₂)))).det ≠ 0 := by
      rcases hwit with ⟨K, _, _, w0, hw0, hdet0⟩
      refine ⟨K, inferInstance, inferInstance, w0 ∘ eV', hw0.comp eV'.injective, ?_⟩
      suffices hEq : (genBorderedMat (inducedTournament L' (fun v => ∀ i : Fin m', v ≠ a' i)) (w0 ∘ eV') d_end e₂ (m' + (k + 1))
          (Fin.addCases (fun i => ⟨tgt' i, fun j => (hdisj' j i).symm⟩)
                        (fun c => ⟨anchor0' c, fun j => (hanc0' j c).symm⟩))
          (Fin.addCases (fun i q => if q.1 = tgt' i then 0 else L'.adj q.1 (a' i) + L'.adj q.1 (tgt' i))
                        (fun c q => ind0' c q.1))
          (Fin.addCases
            (fun i₁ => Fin.addCases
              (fun i₂ => if tgt' i₁ = tgt' i₂ then 0 else
                L'.adj (a' i₁) (a' i₂) + L'.adj (a' i₁) (tgt' i₂) + L'.adj (tgt' i₁) (a' i₂) + L'.adj (tgt' i₁) (tgt' i₂))
              (fun c₂ => ind0' c₂ (a' i₁) + ind0' c₂ (tgt' i₁)))
            (fun c₁ => Fin.addCases
              (fun i₂ => ind0' c₁ (a' i₂) + ind0' c₁ (tgt' i₂))
              (fun c₂ => delta0' c₁ c₂)))).det =
          (genBorderedMat (inducedTournament L (fun v => ∀ i : Fin (m' + 1), v ≠ a i)) w0 d_end e₂ ((m' + 1) + k)
            (Fin.addCases (fun i => ⟨tgt i, fun j => (hdisj j i).symm⟩)
                          (fun c => ⟨anchor0 c, fun j => (hanc0 j c).symm⟩))
            (Fin.addCases (fun i q => if q.1 = tgt i then 0 else L.adj q.1 (a i) + L.adj q.1 (tgt i))
                          (fun c q => ind0 c q.1))
            (Fin.addCases
              (fun i₁ => Fin.addCases
                (fun i₂ => if tgt i₁ = tgt i₂ then 0 else
                  L.adj (a i₁) (a i₂) + L.adj (a i₁) (tgt i₂) + L.adj (tgt i₁) (a i₂) + L.adj (tgt i₁) (tgt i₂))
                (fun c₂ => ind0 c₂ (a i₁) + ind0 c₂ (tgt i₁)))
              (fun c₁ => Fin.addCases
                (fun i₂ => ind0 c₁ (a i₂) + ind0 c₁ (tgt i₂))
                (fun c₂ => delta0 c₁ c₂)))).det by
        rw [hEq]; exact hdet0
      refine genBorderedMat_det_congr
        (inducedTournament L' _) (inducedTournament L _) eV' (fun _ _ => rfl) w0 rfl σ
        _ _
        (fun c => by
          refine Fin.addCases (fun i => ?_) (fun c₀ => ?_) c
          · rw [Fin.addCases_left, hσ_left, Fin.addCases_left]; rfl
          · refine Fin.cases ?_ (fun c₁ => ?_) c₀
            · rw [Fin.addCases_right, hσ_mid, Fin.addCases_left]; rfl
            · rw [Fin.addCases_right, hσ_right, Fin.addCases_right]; rfl)
        _ _
        (fun c q => by
          refine Fin.addCases (fun i => ?_) (fun c₀ => ?_) c
          · rw [Fin.addCases_left, hσ_left, Fin.addCases_left]
            by_cases hq : q.1.1 = tgt i.castSucc
            · have hq' : q.1 = tgt' i := Subtype.ext hq
              simp [hq', tgt', eV']
            · have hq' : q.1 ≠ tgt' i := fun h => hq (congrArg Subtype.val h)
              simp [hq, hq', L', inducedTournament, a', tgt', eV']
          · refine Fin.cases ?_ (fun c₁ => ?_) c₀
            · rw [Fin.addCases_right, hσ_mid, Fin.addCases_left]
              by_cases hq : q.1.1 = r_last
              · have hq' : q.1 = r' := Subtype.ext hq
                simp [hq', ind0', r', r_last, eV']
              · have hq' : q.1 ≠ r' := fun h => hq (congrArg Subtype.val h)
                simp [hq, hq', ind0', a_last, r_last, eV']
            · rw [Fin.addCases_right, hσ_right, Fin.addCases_right]; rfl)
        _ _
        (fun c₁ c₂ => by
          induction c₁ using Fin.addCases with
          | left i₁ =>
            induction c₂ using Fin.addCases with
            | left i₂ =>
              intro hne
              rw [Fin.addCases_left, Fin.addCases_left, hσ_left, hσ_left, Fin.addCases_left, Fin.addCases_left]
              have htne : tgt i₁.castSucc ≠ tgt i₂.castSucc := fun h => hne (by
                simp only [Fin.addCases_left]; exact Subtype.ext (Subtype.ext h))
              have htne' : tgt' i₁ ≠ tgt' i₂ := fun h => htne (congrArg Subtype.val h)
              simp [htne, htne', L', inducedTournament, a', tgt']
            | right d₂ =>
              refine Fin.cases ?_ (fun c₂' => ?_) d₂
              · intro hne
                rw [Fin.addCases_left, Fin.addCases_right, hσ_left, hσ_mid, Fin.addCases_left, Fin.addCases_left]
                have htne : tgt i₁.castSucc ≠ r_last := fun h => hne (by
                  simp only [Fin.addCases_left, Fin.addCases_right, anchor0', Fin.cons_zero]
                  exact Subtype.ext (Subtype.ext h))
                have h1 : a' i₁ ≠ r' := fun h => hdisj i₁.castSucc (Fin.last m') (congrArg Subtype.val h)
                have h2 : tgt' i₁ ≠ r' := fun h => htne (congrArg Subtype.val h)
                simp only [ind0', Fin.cons_zero, h1, h2, ↓reduceIte, htne, a', tgt', a_last, r_last]
                ring
              · intro _
                rw [Fin.addCases_left, Fin.addCases_right, hσ_left, hσ_right, Fin.addCases_left, Fin.addCases_right]
                rfl
          | right d₁ =>
            refine Fin.cases ?_ (fun c₁' => ?_) d₁
            · induction c₂ using Fin.addCases with
              | left i₂ =>
                intro hne
                rw [Fin.addCases_right, Fin.addCases_left, hσ_mid, hσ_left, Fin.addCases_left, Fin.addCases_left]
                have htne : r_last ≠ tgt i₂.castSucc := fun h => hne (by
                  simp only [Fin.addCases_left, Fin.addCases_right, anchor0', Fin.cons_zero]
                  exact Subtype.ext (Subtype.ext h))
                have h1 : a' i₂ ≠ r' := fun h => hdisj i₂.castSucc (Fin.last m') (congrArg Subtype.val h)
                have h2 : tgt' i₂ ≠ r' := fun h => htne (congrArg Subtype.val h).symm
                simp only [ind0', Fin.cons_zero, h1, h2, ↓reduceIte, htne, a', tgt', a_last, r_last]
                rw [← add_assoc, h4symm (a i₂.castSucc) (tgt i₂.castSucc) (a (Fin.last m')) (tgt (Fin.last m'))
                  (fun h => Fin.castSucc_ne_last i₂ (ha_inj h))
                  (hdisj i₂.castSucc (Fin.last m'))
                  (hdisj (Fin.last m') i₂.castSucc).symm
                  htne.symm]
              | right d₂ =>
                refine Fin.cases ?_ (fun c₂' => ?_) d₂
                · intro hne; exfalso; exact hne rfl
                · intro _
                  rw [Fin.addCases_right, Fin.addCases_right, hσ_mid, hσ_right, Fin.addCases_left, Fin.addCases_right]
                  rfl
            · induction c₂ using Fin.addCases with
              | left i₂ =>
                intro _
                rw [Fin.addCases_right, Fin.addCases_left, hσ_right, hσ_left, Fin.addCases_right, Fin.addCases_left]
                rfl
              | right d₂ =>
                refine Fin.cases ?_ (fun c₂' => ?_) d₂
                · intro _
                  rw [Fin.addCases_right, Fin.addCases_right, hσ_right, hσ_mid, Fin.addCases_right, Fin.addCases_left]
                  rfl
                · intro _
                  rw [Fin.addCases_right, Fin.addCases_right, hσ_right, hσ_right, Fin.addCases_right, Fin.addCases_right]
                  rfl)
    -- Apply IH on `V'` to get a witness for `genBorderedMat L' w' (d_end + m') e₂ (k + 1) anchor0' ind0' delta0'`!
    rcases ih L' d_end e₂ a' tgt' ha'_inj hdisj' anchor0' hanc0' ind0' hind0' delta0' hwit' with
      ⟨K, _, _, w', hw', hdet'⟩
    -- Finally apply `genBordered_coalesce` to coalesce `a_last → r_last`!
    have hd_pos : 1 ≤ d_end + (m' + 1) := by omega
    have hdet'_cast : (genBorderedMat L' w' (d_end + (m' + 1) - 1) e₂ (k + 1) anchor0' ind0' delta0').det ≠ 0 := by
      have : d_end + (m' + 1) - 1 = d_end + m' := by omega
      rwa [this]
    rcases genBordered_coalesce L har hd_pos anchor0 (fun c => (hanc0 (Fin.last m') c).symm)
      ind0 delta0 w' hw' hdet'_cast with ⟨w, hw, hdet⟩
    exact ⟨RatFunc K, inferInstance, inferInstance, w, hw, hdet⟩

/-- Clean `k = 0` specialization of `genBordered_multi_coalesce_aux`:
coalesces `m` pairwise distinct vertices `a : Fin m → V` into `tgt : Fin m → V` starting from `k = 0`! -/
theorem genBordered_multi_coalesce {V : Type} [Fintype V] [DecidableEq V]
    (L : Tournament V) (d_end e₂ m : ℕ)
    (a tgt : Fin m → V) (ha_inj : Function.Injective a) (hdisj : ∀ i j, a i ≠ tgt j)
    (hwit :
      let V_rem := {v : V // ∀ i : Fin m, v ≠ a i}
      let L_rem := inducedTournament L (fun v => ∀ i : Fin m, v ≠ a i)
      let anchor_rem : Fin m → V_rem := fun i => ⟨tgt i, fun j => (hdisj j i).symm⟩
      let ind_rem : Fin m → V_rem → ZMod 2 :=
        fun i q => if q.1 = tgt i then 0 else L.adj q.1 (a i) + L.adj q.1 (tgt i)
      let delta_rem : Fin m → Fin m → ZMod 2 :=
        fun i₁ i₂ => if tgt i₁ = tgt i₂ then 0 else
          L.adj (a i₁) (a i₂) + L.adj (a i₁) (tgt i₂) + L.adj (tgt i₁) (a i₂) + L.adj (tgt i₁) (tgt i₂)
      ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w0 : V_rem → K),
        Function.Injective w0 ∧
        (genBorderedMat L_rem w0 d_end e₂ m anchor_rem ind_rem delta_rem).det ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (w : V → K),
      Function.Injective w ∧
      (genBorderedMat L w (d_end + m) e₂ 0 Fin.elim0 Fin.elim0 Fin.elim0).det ≠ 0 := by
  refine genBordered_multi_coalesce_aux m L d_end e₂ a tgt ha_inj hdisj
    Fin.elim0 (fun _ c => Fin.elim0 c) Fin.elim0 (fun c => Fin.elim0 c) Fin.elim0 ?_
  rcases hwit with ⟨K, _, _, w0, hw0, hdet0⟩
  refine ⟨K, inferInstance, inferInstance, w0, hw0, ?_⟩
  suffices hEq : (genBorderedMat (inducedTournament L (fun v => ∀ i : Fin m, v ≠ a i))
      (w0 ∘ (Equiv.refl _)) d_end e₂ (m + 0)
      (Fin.addCases (fun i => ⟨tgt i, fun j => (hdisj j i).symm⟩) (fun c : Fin 0 => ⟨Fin.elim0 c, fun j => (Fin.elim0 c)⟩))
      (Fin.addCases (fun i q => if q.1 = tgt i then 0 else L.adj q.1 (a i) + L.adj q.1 (tgt i)) (fun (c : Fin 0) q => (Fin.elim0 c : V → ZMod 2) q.1))
      (Fin.addCases
        (fun i₁ => Fin.addCases
          (fun i₂ => if tgt i₁ = tgt i₂ then 0 else
            L.adj (a i₁) (a i₂) + L.adj (a i₁) (tgt i₂) + L.adj (tgt i₁) (a i₂) + L.adj (tgt i₁) (tgt i₂))
          (fun c₂ : Fin 0 => (Fin.elim0 c₂ : V → ZMod 2) (a i₁) + (Fin.elim0 c₂ : V → ZMod 2) (tgt i₁)))
        (fun c₁ : Fin 0 => Fin.addCases
          (fun i₂ => (Fin.elim0 c₁ : V → ZMod 2) (a i₂) + (Fin.elim0 c₁ : V → ZMod 2) (tgt i₂))
          (fun c₂ : Fin 0 => (Fin.elim0 c₁ : Fin 0 → ZMod 2) c₂)))).det =
      (genBorderedMat (inducedTournament L (fun v => ∀ i : Fin m, v ≠ a i)) w0 d_end e₂ m
        (fun i => ⟨tgt i, fun j => (hdisj j i).symm⟩)
        (fun i q => if q.1 = tgt i then 0 else L.adj q.1 (a i) + L.adj q.1 (tgt i))
        (fun i₁ i₂ => if tgt i₁ = tgt i₂ then 0 else
          L.adj (a i₁) (a i₂) + L.adj (a i₁) (tgt i₂) + L.adj (tgt i₁) (a i₂) + L.adj (tgt i₁) (tgt i₂))).det by
    change (genBorderedMat _ (w0 ∘ Equiv.refl _) _ _ _ _ _ _).det ≠ 0
    rw [hEq]; exact hdet0
  refine genBorderedMat_det_congr
    (inducedTournament L _) (inducedTournament L _) (Equiv.refl _) (fun _ _ => rfl) w0 rfl
    (finCongr (Nat.add_zero m))
    _ _ (fun c => by
      have hc : c = Fin.castAdd 0 ((finCongr (Nat.add_zero m)) c) := Fin.ext (by simp)
      rw [hc, Fin.addCases_left]; rfl)
    _ _ (fun c q => by
      have hc : c = Fin.castAdd 0 ((finCongr (Nat.add_zero m)) c) := Fin.ext (by simp)
      rw [hc, Fin.addCases_left]; rfl)
    _ _ (fun c₁ c₂ _ => by
      have h1 : c₁ = Fin.castAdd 0 ((finCongr (Nat.add_zero m)) c₁) := Fin.ext (by simp)
      have h2 : c₂ = Fin.castAdd 0 ((finCongr (Nat.add_zero m)) c₂) := Fin.ext (by simp)
      rw [h1, h2, Fin.addCases_left, Fin.addCases_left]; rfl)

/-- **Theorem 1.3, Lemma 2a (`extract_even_partition`):**
For every `t ≥ 1` and every tournament `L` on `2t + 4` vertices, using `pfaffian_halving_mod2`
(`RedeiPfaffianHalving.lean`) we constructively extract a target `r` and `t` distinct vertices
`a : Fin t → V` (`a i ≠ r`) such that on `R = {v // v ≠ r ∧ ∀ i, v ≠ a i}`, the difference matrix
`E_{i, q} = L_{q, a_i} + L_{q, r}` satisfies `AffColIndep E` (`rk([E | 1_R]) = t + 1`). -/
theorem extract_even_partition {V : Type} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht : 1 ≤ t) (hN : Fintype.card V = 2 * t + 4) (L : Tournament V) :
    ∃ (r : V) (a : Fin t → V),
      Function.Injective a ∧ (∀ i : Fin t, a i ≠ r) ∧
      AffColIndep (fun (i : Fin t) (q : {v : V // v ≠ r ∧ ∀ j : Fin t, v ≠ a j}) =>
        L.adj q.1 (a i) + L.adj q.1 r) := by
  classical
  rcases pfaffian_halving_mod2 L (t + 2) (by omega) with
    ⟨R₁, D₁, hR₁card, hD₁card, hdisj, hunion, hdetBlk⟩
  let m := t + 2
  let eR₁ : Fin m ≃ R₁ := (Fintype.equivFinOfCardEq (by simp [m, hR₁card])).symm
  let eD₁ : Fin m ≃ D₁ := (Fintype.equivFinOfCardEq (by simp [m, hD₁card])).symm
  let M : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun i j => L.adj (eR₁ i).1 (eD₁ j).1
  have hMdet : M.det = 1 := by
    rw [← detBlock_eq_det L R₁ D₁ eR₁ eD₁]; exact hdetBlk
  -- Solve `M *ᵥ x = 1` over `ZMod 2` using `M⁻¹`!
  have hunit : IsUnit M.det := by rw [hMdet]; exact isUnit_one
  let x : Fin m → ZMod 2 := M⁻¹ *ᵥ (fun _ => 1)
  have hMx : M *ᵥ x = fun _ => 1 := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  -- `x` is nonzero (`m ≥ 3`), so pick `j_b` with `x j_b = 1` and `j_r ≠ j_b`!
  have hx_ne : ∃ j_b : Fin m, x j_b = 1 := by
    by_contra hall
    push Not at hall
    have hx0 : x = 0 := funext fun j => by
      have hz2 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
      exact hz2 (x j) (hall j)
    have h01 := congrFun hMx ⟨0, by omega⟩
    rw [hx0, Matrix.mulVec_zero] at h01
    exact zero_ne_one h01
  rcases hx_ne with ⟨j_b, hxb⟩
  have hex_r : ∃ j_r : Fin m, j_r ≠ j_b := by
    by_cases h0 : (⟨0, by omega⟩ : Fin m) = j_b
    · exact ⟨⟨1, by omega⟩, fun h => by
        rw [← h0] at h
        have hv : (1 : ℕ) = 0 := congrArg Fin.val h
        omega⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hex_r with ⟨j_r, hjr⟩
  let D_idx : Finset (Fin m) := (Finset.univ.erase j_b).erase j_r
  have hD_card : D_idx.card = t := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ j_r⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j_b), Finset.card_univ, Fintype.card_fin]
    omega
  let eD : Fin t ≃ D_idx := (Fintype.equivFinOfCardEq (by simp [hD_card])).symm
  let r : V := (eD₁ j_r).1
  let a : Fin t → V := fun i => (eD₁ (eD i).1).1
  have ha_inj : Function.Injective a := fun i₁ i₂ h =>
    eD.injective (Subtype.ext (eD₁.injective (Subtype.ext h)))
  have har : ∀ i : Fin t, a i ≠ r := fun i h => by
    have h1 : (eD i).1 = j_r := eD₁.injective (Subtype.ext h)
    exact (Finset.mem_erase.mp (eD i).2).1 h1
  refine ⟨r, a, ha_inj, har, ?_⟩
  intro c α hrel
  -- Every `p ∈ R₁` belongs to `R = {v // v ≠ r ∧ ∀ j, v ≠ a j}` since `Disjoint R₁ D₁`!
  have hR₁_sub : ∀ i : Fin m, (eR₁ i).1 ≠ r ∧ ∀ j : Fin t, (eR₁ i).1 ≠ a j := fun i =>
    ⟨fun h => Finset.disjoint_left.mp hdisj (eR₁ i).2 (h ▸ (eD₁ j_r).2),
     fun j h => Finset.disjoint_left.mp hdisj (eR₁ i).2 (h ▸ (eD₁ (eD j).1).2)⟩
  -- Build the column vector `u : Fin m → ZMod 2` with `M *ᵥ u = 0`!
  let u : Fin m → ZMod 2 := fun j =>
    (if hj : j ∈ D_idx then c (eD.symm ⟨j, hj⟩) else 0) +
    (if j = j_r then ∑ i : Fin t, c i else 0) +
    α * x j
  have hMu : M *ᵥ u = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hrel_i := hrel ⟨(eR₁ i).1, hR₁_sub i⟩
    -- Split `∑ j : Fin m, M i j * u j` into 3 sums matching `hrel_i`!
    have hsplit : (∑ j : Fin m, M i j * u j) =
        (∑ j : Fin m, M i j * (if hj : j ∈ D_idx then c (eD.symm ⟨j, hj⟩) else 0)) +
        (∑ j : Fin m, M i j * (if j = j_r then ∑ k : Fin t, c k else 0)) +
        (∑ j : Fin m, M i j * (α * x j)) := by
      simp_rw [u, mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    have s1 : (∑ j : Fin m, M i j * (if hj : j ∈ D_idx then c (eD.symm ⟨j, hj⟩) else 0)) =
        ∑ k : Fin t, c k * L.adj (eR₁ i).1 (a k) := by
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin m => j ∈ D_idx)
        (fun j _ hne => by by_contra hj; exact hne (by rw [dif_neg hj, mul_zero]))]
      refine Finset.sum_bij (fun j hj => eD.symm ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ h1 j₂ h2 heq => by
          have := congrArg (fun k : Fin t => (eD k).1) heq
          simpa using this)
        (fun k _ => ⟨(eD k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eD k).2⟩, by simp⟩)
        (fun j hj => by
          have hjD : j ∈ D_idx := (Finset.mem_filter.mp hj).2
          rw [dif_pos hjD]
          simp only [M, Matrix.of_apply, a, Equiv.apply_symm_apply]; ring)
    have s2 : (∑ j : Fin m, M i j * (if j = j_r then ∑ k : Fin t, c k else 0)) =
        ∑ k : Fin t, c k * L.adj (eR₁ i).1 r := by
      rw [Finset.sum_eq_single j_r]
      · rw [if_pos rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by simp only [M, Matrix.of_apply, r]; ring
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ j_r) h
    have s3 : (∑ j : Fin m, M i j * (α * x j)) = α := by
      have h1 : (∑ j : Fin m, M i j * (α * x j)) = α * (M *ᵥ x) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hMx, mul_one]
    rw [s1, s2, s3, ← Finset.sum_add_distrib]
    have hsum_eq : (∑ k : Fin t, (c k * L.adj (eR₁ i).1 (a k) + c k * L.adj (eR₁ i).1 r)) =
        ∑ k : Fin t, c k * (L.adj (eR₁ i).1 (a k) + L.adj (eR₁ i).1 r) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq]; exact hrel_i
  have hu0 : u = 0 := by
    have := congrArg (M⁻¹ *ᵥ ·) hMu
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  -- Evaluate `u j_b = 0` to get `α = 0`!
  have hα0 : α = 0 := by
    have hjb := congrFun hu0 j_b
    have hjb_not : j_b ∉ D_idx := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    simp only [u, dif_neg hjb_not, if_neg hjr.symm, hxb, mul_one, zero_add, Pi.zero_apply] at hjb
    exact hjb
  refine ⟨fun k => ?_, hα0⟩
  have hjk := congrFun hu0 (eD k).1
  have hj_ne_r : (eD k).1 ≠ j_r := (Finset.mem_erase.mp (eD k).2).1
  simp only [u, dif_pos (eD k).2, if_neg hj_ne_r, hα0, zero_mul, add_zero, Pi.zero_apply,
    Subtype.coe_eta, Equiv.symm_apply_apply] at hjk
  exact hjk

/-- **Theorem 1.3 (Even Case — ALL `t ≥ 1`, i.e., `N = 6, 8, 10, 12, ...`, 100% Pure Math):**
For EVERY `t ≥ 1` and EVERY tournament `L` on `N = 2t + 4` vertices, the bilinear form
`B_{2t + 4, L}` on `P_{2t, 1}` is non-degenerate over BOTH `𝔽₂(w₁, ..., w_N)` AND `ℚ(w₁, ..., w_N)`! -/
theorem conjd_e2_eq_1_even {t : ℕ} (ht : 1 ≤ t) (L : Tournament (Fin (2 * t + 4))) :
    (biformMat L (genNodes (2 * t + 4) (ZMod 2)) (2 * t) 1).det ≠ 0 ∧
    (biformMat L (genNodes (2 * t + 4) ℚ) (2 * t) 1).det ≠ 0 := by
  -- Step 1: Extract `(r, a : Fin t → Fin (2t + 4))` with `AffColIndep E` on `R` (`|R| = t + 3`)!
  rcases extract_even_partition ht (Fintype.card_fin (2 * t + 4)) L with
    ⟨r, a, ha_inj, har, hIndep⟩
  let V_rem := {v : Fin (2 * t + 4) // ∀ i : Fin t, v ≠ a i}
  let r_rem : V_rem := ⟨r, fun i => (har i).symm⟩
  let R := {v : Fin (2 * t + 4) // v ≠ r ∧ ∀ i : Fin t, v ≠ a i}
  let R' := {v : V_rem // v ≠ r_rem}
  let eR : R' ≃ R :=
    { toFun := fun q => ⟨q.1.1, fun h => q.2 (Subtype.ext h), q.1.2⟩
      invFun := fun q => ⟨⟨q.1, q.2.2⟩, fun h => q.2.1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- Step 2: Compute `|R| = t + 3 ≥ t + 1` and apply Lemma 4 (`det_WtildeE_ne_zero`)!
  have hcardR : t + 1 ≤ Fintype.card R := by
    let S_del : Finset (Fin (2 * t + 4)) := insert r (Finset.univ.image a)
    have hS_card : S_del.card = t + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [har]),
        Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
    have hR_eq : Fintype.card R = (Finset.univ \ S_del).card := by
      rw [Fintype.card_subtype]; congr 1; ext v
      simp [S_del, eq_comm]
    rw [hR_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hS_card]
    omega
  let E : Fin t → R → ZMod 2 := fun i q => L.adj q.1 (a i) + L.adj q.1 r
  rcases det_WtildeE_ne_zero t ht R hcardR E hIndep with ⟨K0, _, _, wR, hwR, hHdet⟩
  -- Step 3: Transport `(wR, hHdet)` to `R'` and apply `same_vertex_wr_infty` (`e₂' = 0`)!
  let ind_rem : Fin t → V_rem → ZMod 2 :=
    fun i q => if q.1 = r then 0 else L.adj q.1 (a i) + L.adj q.1 r
  have hind_r : ∀ i : Fin t, ind_rem i r_rem = 0 := fun i => by simp [ind_rem, r_rem]
  have hHdet' : (HmatSq (wR ∘ eR) 1 (fun i (q : R') => ind_rem i q.1)).det ≠ 0 := by
    have hEq : HmatSq (wR ∘ eR) 1 (fun i (q : R') => ind_rem i q.1) = HmatSq wR 1 E := by
      ext i j
      simp only [HmatSq, Hmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.refl_apply, Matrix.of_apply]
      rw [← Equiv.sum_comp eR]
      refine Finset.sum_congr rfl fun q _ => by
        have hqr : q.1.1 ≠ r := fun h => q.2 (Subtype.ext h)
        rw [lagWt_reindex eR wR q]
        simp [ind_rem, hqr, E, eR]
    rwa [hEq]
  have hBdet : (boxBlock (inducedTournament (inducedTournament L _) (fun v => v ≠ r_rem))
      (wR ∘ eR) (t - 1) 0).det ≠ 0 := by
    have : IsEmpty (Fin (t - 1 + 1) × Fin 0) := inferInstance
    rw [Matrix.det_isEmpty]; exact one_ne_zero
  rcases same_vertex_wr_infty (inducedTournament L (fun v => ∀ i : Fin t, v ≠ a i)) r_rem
    (by omega : (t - 1) + 1 = t * (0 + 1)) ind_rem hind_r (wR ∘ eR) (hwR.comp eR.injective)
    hHdet' hBdet with ⟨w1, hw1, hdet1⟩
  -- Step 4: Coalesce `a 0, ..., a (t-1)` into `r` via `genBordered_multi_coalesce`!
  have hmulti := genBordered_multi_coalesce L (t - 1) 1 t a (fun _ => r) ha_inj (fun i _ => har i)
    ⟨RatFunc K0, inferInstance, inferInstance, w1, hw1, by
      simpa only [r_rem, ind_rem, ↓reduceIte] using hdet1⟩
  rcases hmulti with ⟨K2, _, _, w2, hw2, hdet2⟩
  -- Step 5: Convert `k = 0` to `b3Mat` and lift to `biformMat` over BOTH `𝔽₂(w)` AND `ℚ(w)`!
  have hd_eq : (t - 1) + t = 2 * t - 1 := by omega
  rw [hd_eq, genBorderedMat_k0_det_eq_b3Mat] at hdet2
  have hb3 := (b3_gen_and_rat_of_char2_witness L ⟨K2, inferInstance, inferInstance, w2, hw2, hdet2⟩).1
  exact biform_nondeg_of_b3_det_ne_zero (by omega) (le_refl 1) (by omega) L hb3

end Theorem13

/-! ### Section 6: Theorem 1.13 (Conjecture D for the ENTIRE Infinite Family `N = 4s + 5, (4s, 2)`, ALL `s ≥ 1`) -/

section Theorem113

open scoped Matrix

/-- In characteristic 2, `det [[0, B], [Bᵀ, 0]] = (det B)^2` for any square matrix `B`. -/
lemma det_fromBlocks_offdiag_char2 {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [CharP K 2]
    (B : Matrix n n K) :
    (Matrix.fromBlocks (0 : Matrix n n K) B Bᵀ 0).det = B.det * B.det := by
  have hswap : (Matrix.fromBlocks (0 : Matrix n n K) B Bᵀ 0).submatrix (Equiv.sumComm n n) id =
      Matrix.fromBlocks Bᵀ 0 0 B := by
    ext x y; cases x <;> cases y <;> rfl
  have hdet : ((Matrix.fromBlocks (0 : Matrix n n K) B Bᵀ 0).submatrix (Equiv.sumComm n n) id).det =
      (Matrix.fromBlocks (0 : Matrix n n K) B Bᵀ 0).det := by
    rw [Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.sumComm n n)) with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]; simp [char2_neg_eq]
  rw [← hdet, hswap, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose]

set_option maxHeartbeats 400000 in
/-- **Theorem 1.13 Step 4 (Abstract-Field Two-Target Split-Box `τ = t⁻⁴ → ∞` Limit):**
On `V` with two distinct targets `r₁ ≠ r₂` and `R := {v : V // v ≠ r₁ ∧ v ≠ r₂}` of cardinality `2s + 3` (`s ≥ 1`):
given `2s` borders (`Fin s` anchored at `r₁`, `Fin s` anchored at `r₂`) with `ind₁ c r₁ = 0`, `ind₂ c r₂ = 0`,
and an abstract char-2 field `K` with injective `w0 : R → K`, distinct nonzero `α₁, α₂ : K`, and
BOTH `(HmatSq w0 2 E₁).det ≠ 0` AND `(HmatSq w0 2 E₂).det ≠ 0`:
specializing `w r₁ = α₁ t⁻⁴`, `w r₂ = α₂ t⁻⁴`, `w q = w0 q` in `RatFunc K` and passing to the split box basis
`t⁻³ ((Y + w r₂) X^i ⊕ (Y + w r₁) X^i)` with `t¹¹`-scaled borders kills BOTH `B_box = O(t²)` AND `D₁₂ = O(t²)`
at `t = 0` while converging to `diag(c₁ H₁, c₂ H₂)` — proving `(genBorderedMat ...).det ≠ 0`! -/
theorem two_target_split_box_limit {V K : Type} [Fintype V] [DecidableEq V] [Field K] [CharP K 2]
    (L : Tournament V) {s : ℕ} (hs : 1 ≤ s)
    (r₁ r₂ : V) (hr₁₂ : r₁ ≠ r₂)
    (hcardR : Fintype.card {v : V // v ≠ r₁ ∧ v ≠ r₂} = 2 * s + 3)
    (ind : Fin (s + s) → V → ZMod 2)
    (hind₁ : ∀ c : Fin s, ind (Fin.castAdd s c) r₁ = 0)
    (hind₂ : ∀ c : Fin s, ind (Fin.natAdd s c) r₂ = 0)
    (delta : Fin (s + s) → Fin (s + s) → ZMod 2)
    (w0 : {v : V // v ≠ r₁ ∧ v ≠ r₂} → K) (hw0 : Function.Injective w0)
    (α₁ α₂ : K) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hα₁₂ : α₁ ≠ α₂)
    (hH₁ : (HmatSq w0 2 (fun c q => ind (Fin.castAdd s c) q.1)).det ≠ 0)
    (hH₂ : (HmatSq w0 2 (fun c q => ind (Fin.natAdd s c) q.1)).det ≠ 0) :
    let anchor : Fin (s + s) → V := Fin.addCases (fun _ => r₁) (fun _ => r₂)
    ∃ w : V → RatFunc K, Function.Injective w ∧
      (genBorderedMat L w (2 * s - 1) 2 (s + s) anchor ind delta).det ≠ 0 := by
  let R := {v : V // v ≠ r₁ ∧ v ≠ r₂}
  let anchor : Fin (s + s) → V := Fin.addCases (fun _ => r₁) (fun _ => r₂)
  let t : RatFunc K := RatFunc.X
  have ht_eq : (eps0 (K := K) : RatFunc K) = t := rfl
  have ht_ne : t ≠ 0 := RatFunc.X_ne_zero
  have hC0_add : ∀ a b : K, C0 (a + b) = C0 a + C0 b := fun a b => Subtype.ext (by simp [C0_val, map_add])
  have hC0_mul : ∀ a b : K, C0 (a * b) = C0 a * C0 b := fun a b => Subtype.ext (by simp [C0_val, map_mul])
  have hC0_pow : ∀ (a : K) (n : ℕ), C0 (a ^ n) = C0 a ^ n := fun a n => Subtype.ext (by simp [C0_val, map_pow])
  -- Define the `t = eps0` node specialization `w : V → RatFunc K`:
  let w : V → RatFunc K := fun v =>
    if h1 : v = r₁ then (C0 α₁ : RatFunc K) * (t ^ 4)⁻¹
    else if h2 : v = r₂ then (C0 α₂ : RatFunc K) * (t ^ 4)⁻¹
    else (C0 (w0 ⟨v, h1, h2⟩) : RatFunc K)
  have hw_r₁ : w r₁ = (C0 α₁ : RatFunc K) * (t ^ 4)⁻¹ := by simp [w]
  have hw_r₂ : w r₂ = (C0 α₂ : RatFunc K) * (t ^ 4)⁻¹ := by simp [w, hr₁₂.symm]
  have hw_R : ∀ q : R, w q.1 = (C0 (w0 q) : RatFunc K) := fun q => by simp [w, q.2.1, q.2.2]
  have hw_inj : Function.Injective w := by
    intro x y hxy
    have hnot_eq_pole : ∀ (α c : K), α ≠ 0 → (C0 α : RatFunc K) * (t ^ 4)⁻¹ ≠ C0 c := fun α c hα h => by
      have hmul : (C0 c * eps0 ^ 4 : Reg0 K) = C0 α := by
        apply Subtype.ext
        change (C0 c : RatFunc K) * t ^ 4 = C0 α
        rw [← h, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 ht_ne), mul_one]
      have hev := congrArg eval0 hmul
      simp only [map_mul, map_pow, eval0_C0, eval0_eps0, zero_pow (by decide : 4 ≠ 0), mul_zero] at hev
      exact hα hev.symm
    by_cases hx1 : x = r₁ <;> by_cases hy1 : y = r₁
    · rw [hx1, hy1]
    · by_cases hy2 : y = r₂
      · rw [hx1, hy2, hw_r₁, hw_r₂] at hxy
        have hC : (C0 α₁ : RatFunc K) = C0 α₂ := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 4 ht_ne)) hxy
        have hev := congrArg eval0 (Subtype.ext hC : (C0 α₁ : Reg0 K) = C0 α₂)
        simp only [eval0_C0] at hev
        exact absurd hev hα₁₂
      · rw [hx1, hw_r₁, hw_R ⟨y, hy1, hy2⟩] at hxy
        exact absurd hxy (hnot_eq_pole α₁ (w0 ⟨y, hy1, hy2⟩) hα₁)
    · by_cases hx2 : x = r₂
      · rw [hx2, hy1, hw_r₁, hw_r₂] at hxy
        have hC : (C0 α₂ : RatFunc K) = C0 α₁ := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 4 ht_ne)) hxy
        have hev := congrArg eval0 (Subtype.ext hC : (C0 α₂ : Reg0 K) = C0 α₁)
        simp only [eval0_C0] at hev
        exact absurd hev.symm hα₁₂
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
        simp only [eval0_C0] at hev
        exact congrArg Subtype.val (hw0 hev)
  refine ⟨w, hw_inj, ?_⟩
  -- Key `Reg0 K` factorizations for `w q + w rᵢ`, `w r₁ + w r₂`, and `lagWt w v`:
  let f₁ : R → Reg0 K := fun q => C0 α₁ + eps0 ^ 4 * C0 (w0 q)
  let f₂ : R → Reg0 K := fun q => C0 α₂ + eps0 ^ 4 * C0 (w0 q)
  have hf₁_ev : ∀ q : R, eval0 (f₁ q) = α₁ := fun q => by simp [f₁]
  have hf₂_ev : ∀ q : R, eval0 (f₂ q) = α₂ := fun q => by simp [f₂]
  have hf₁_ne : ∀ q : R, eval0 (f₁ q) ≠ 0 := fun q => by rw [hf₁_ev]; exact hα₁
  have hf₂_ne : ∀ q : R, eval0 (f₂ q) ≠ 0 := fun q => by rw [hf₂_ev]; exact hα₂
  have hwr_diff : w r₁ + w r₂ = (C0 (α₁ + α₂) : RatFunc K) * (t ^ 4)⁻¹ := by
    rw [hw_r₁, hw_r₂, ← add_mul, ← Subring.coe_add, hC0_add]
  have hq_r₁ : ∀ q : R, w q.1 + w r₁ = (f₁ q : RatFunc K) * (t ^ 4)⁻¹ := fun q => by
    rw [hw_R q, hw_r₁]
    simp only [f₁, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val]
    have hmul : (t : RatFunc K) ^ 4 * (t ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 ht_ne)
    change (C0 (w0 q) : RatFunc K) + C0 α₁ * (t ^ 4)⁻¹ = (C0 α₁ + t ^ 4 * C0 (w0 q)) * (t ^ 4)⁻¹
    calc
      (C0 (w0 q) : RatFunc K) + C0 α₁ * (t ^ 4)⁻¹
        = C0 α₁ * (t ^ 4)⁻¹ + (t ^ 4 * (t ^ 4)⁻¹) * C0 (w0 q) := by rw [hmul]; ring
      _ = _ := by ring
  have hq_r₂ : ∀ q : R, w q.1 + w r₂ = (f₂ q : RatFunc K) * (t ^ 4)⁻¹ := fun q => by
    rw [hw_R q, hw_r₂]
    simp only [f₂, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val]
    have hmul : (t : RatFunc K) ^ 4 * (t ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 ht_ne)
    change (C0 (w0 q) : RatFunc K) + C0 α₂ * (t ^ 4)⁻¹ = (C0 α₂ + t ^ 4 * C0 (w0 q)) * (t ^ 4)⁻¹
    calc
      (C0 (w0 q) : RatFunc K) + C0 α₂ * (t ^ 4)⁻¹
        = C0 α₂ * (t ^ 4)⁻¹ + (t ^ 4 * (t ^ 4)⁻¹) * C0 (w0 q) := by rw [hmul]; ring
      _ = _ := by ring
  -- Exact Lagrange weights `lagWt w v`:
  -- (a) For `q : R`: `lagWt w q.1 = t^8 * (lagRegR q : RatFunc K)`
  let lagRegR : R → Reg0 K := fun q =>
    C0 (lagWt w0 q) * invReg0 (f₁ q) (hf₁_ne q) * invReg0 (f₂ q) (hf₂_ne q)
  have hlag_R : ∀ q : R, lagWt w q.1 = t ^ 8 * (lagRegR q : RatFunc K) := fun q => by
    have hprod : (∏ v ∈ Finset.univ.erase q.1, (w q.1 - w v)) =
        (w q.1 + w r₁) * (w q.1 + w r₂) * (C0 (∏ u ∈ Finset.univ.erase q, (w0 q - w0 u)) : RatFunc K) := by
      have hr1_mem : r₁ ∈ (Finset.univ : Finset V).erase q.1 := Finset.mem_erase.mpr ⟨q.2.1.symm, Finset.mem_univ _⟩
      have hr2_mem : r₂ ∈ ((Finset.univ : Finset V).erase q.1).erase r₁ :=
        Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_erase.mpr ⟨q.2.2.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.mul_prod_erase _ _ hr1_mem, ← Finset.mul_prod_erase _ _ hr2_mem, ← mul_assoc,
        char2_sub_eq_add, char2_sub_eq_add]
      congr 1
      rw [C0_val, map_prod]
      refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1⟩)
        (fun v hv => Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u hu => ⟨u.1, Finset.mem_erase.mpr ⟨u.2.2, Finset.mem_erase.mpr ⟨u.2.1,
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h), Finset.mem_univ _⟩⟩⟩, rfl⟩)
        (fun v hv => by
          have hv2 : v ≠ r₂ := (Finset.mem_erase.mp hv).1
          have hv1 : v ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          rw [hw_R q, hw_R ⟨v, hv1, hv2⟩, C0_val, C0_val, map_sub])
    unfold lagWt
    rw [hprod, hq_r₁ q, hq_r₂ q, mul_inv, mul_inv, mul_inv, mul_inv, inv_inv]
    simp only [lagRegR, lagWt, Subring.coe_mul, invReg0_val, C0_val, map_inv₀]
    ring
  -- (b) For `r₁` and `r₂`: `lagWt w rᵢ = t^(8*s + 16) * (lagRegPoleᵢ : RatFunc K)`
  have hα₁₂_add : α₁ + α₂ ≠ 0 := by
    intro h; exact hα₁₂ (by rw [← add_zero α₁, ← char2_add_self α₂, ← add_assoc, h, zero_add])
  have hprod_f₁_ne : eval0 (∏ q : R, f₁ q) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun q _ => hf₁_ne q
  have hprod_f₂_ne : eval0 (∏ q : R, f₂ q) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun q _ => hf₂_ne q
  let lagRegPole₁ : Reg0 K :=
    C0 ((α₁ + α₂)⁻¹) * invReg0 (∏ q : R, f₁ q) hprod_f₁_ne
  let lagRegPole₂ : Reg0 K :=
    C0 ((α₁ + α₂)⁻¹) * invReg0 (∏ q : R, f₂ q) hprod_f₂_ne
  have hlag_r₁ : lagWt w r₁ = t ^ (8 * s + 16) * (lagRegPole₁ : RatFunc K) := by
    have hprod : (∏ v ∈ Finset.univ.erase r₁, (w r₁ - w v)) =
        (w r₁ + w r₂) * ∏ q : R, (w q.1 + w r₁) := by
      have hr2_mem : r₂ ∈ (Finset.univ : Finset V).erase r₁ := Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hr2_mem, char2_sub_eq_add]
      congr 1
      refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun q _ => ⟨q.1, Finset.mem_erase.mpr ⟨q.2.2, Finset.mem_erase.mpr ⟨q.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
        (fun v _ => by rw [char2_sub_eq_add, add_comm])
    have hprodR : (∏ q : R, (w q.1 + w r₁)) = ((∏ q : R, f₁ q : Reg0 K) : RatFunc K) * ((t ^ 4)⁻¹) ^ (2 * s + 3) := by
      calc (∏ q : R, (w q.1 + w r₁))
          = ∏ q : R, ((f₁ q : RatFunc K) * (t ^ 4)⁻¹) := Finset.prod_congr rfl fun q _ => hq_r₁ q
        _ = ((∏ q : R, f₁ q : Reg0 K) : RatFunc K) * ((t ^ 4)⁻¹) ^ (2 * s + 3) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardR, SubmonoidClass.coe_finsetProd]
    unfold lagWt
    rw [hprod, hwr_diff, hprodR, mul_inv, mul_inv, mul_inv, inv_pow, inv_inv, inv_inv]
    simp only [lagRegPole₁, Subring.coe_mul, invReg0_val, C0_val, map_inv₀]
    have hpow : t ^ 4 * (t ^ 4) ^ (2 * s + 3) = t ^ (8 * s + 16) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc
      (algebraMap K (RatFunc K) (α₁ + α₂))⁻¹ * t ^ 4 *
          (((∏ q : R, f₁ q : Reg0 K) : RatFunc K)⁻¹ * (t ^ 4) ^ (2 * s + 3))
        = (t ^ 4 * (t ^ 4) ^ (2 * s + 3)) *
            ((algebraMap K (RatFunc K) (α₁ + α₂))⁻¹ * ((∏ q : R, f₁ q : Reg0 K) : RatFunc K)⁻¹) := by ring
      _ = _ := by rw [hpow]
  have hlag_r₂ : lagWt w r₂ = t ^ (8 * s + 16) * (lagRegPole₂ : RatFunc K) := by
    have hprod : (∏ v ∈ Finset.univ.erase r₂, (w r₂ - w v)) =
        (w r₁ + w r₂) * ∏ q : R, (w q.1 + w r₂) := by
      have hr1_mem : r₁ ∈ (Finset.univ : Finset V).erase r₂ := Finset.mem_erase.mpr ⟨hr₁₂, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hr1_mem, char2_sub_eq_add, add_comm (w r₂)]
      congr 1
      refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun q _ => ⟨q.1, Finset.mem_erase.mpr ⟨q.2.1, Finset.mem_erase.mpr ⟨q.2.2, Finset.mem_univ _⟩⟩, rfl⟩)
        (fun v _ => by rw [char2_sub_eq_add, add_comm])
    have hprodR : (∏ q : R, (w q.1 + w r₂)) = ((∏ q : R, f₂ q : Reg0 K) : RatFunc K) * ((t ^ 4)⁻¹) ^ (2 * s + 3) := by
      calc (∏ q : R, (w q.1 + w r₂))
          = ∏ q : R, ((f₂ q : RatFunc K) * (t ^ 4)⁻¹) := Finset.prod_congr rfl fun q _ => hq_r₂ q
        _ = ((∏ q : R, f₂ q : Reg0 K) : RatFunc K) * ((t ^ 4)⁻¹) ^ (2 * s + 3) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardR, SubmonoidClass.coe_finsetProd]
    unfold lagWt
    rw [hprod, hwr_diff, hprodR, mul_inv, mul_inv, mul_inv, inv_pow, inv_inv, inv_inv]
    simp only [lagRegPole₂, Subring.coe_mul, invReg0_val, C0_val, map_inv₀]
    have hpow : t ^ 4 * (t ^ 4) ^ (2 * s + 3) = t ^ (8 * s + 16) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc
      (algebraMap K (RatFunc K) (α₁ + α₂))⁻¹ * t ^ 4 *
          (((∏ q : R, f₂ q : Reg0 K) : RatFunc K)⁻¹ * (t ^ 4) ^ (2 * s + 3))
        = (t ^ 4 * (t ^ 4) ^ (2 * s + 3)) *
            ((algebraMap K (RatFunc K) (α₁ + α₂))⁻¹ * ((∏ q : R, f₂ q : Reg0 K) : RatFunc K)⁻¹) := by ring
      _ = _ := by rw [hpow]
  -- Helper: split any `∑ v : V, g v` into `g r₁ + g r₂ + ∑ q : R, g q.1`!
  have hsum_V : ∀ {α : Type} [AddCommMonoid α] (g : V → α),
      (∑ v : V, g v) = g r₁ + g r₂ + ∑ q : R, g q.1 := fun g => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)]
    have hr2_mem : r₂ ∈ (Finset.univ : Finset V).erase r₁ := Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hr2_mem, ← add_assoc]
    congr 1
    refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun q _ => ⟨q.1, Finset.mem_erase.mpr ⟨q.2.2, Finset.mem_erase.mpr ⟨q.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
      (fun _ _ => rfl)
  -- Build the split-box + scaling matrix `U : Matrix Idx Idx (RatFunc K)`!
  -- Row `(i, 0)` of box ↦ `t⁻³ * ((i, 1) + w r₂ * (i, 0))` (i.e. `(Y + w r₂) X^i`),
  -- Row `(i, 1)` of box ↦ `t⁻³ * ((i, 1) + w r₁ * (i, 0))` (i.e. `(Y + w r₁) X^i`),
  -- Row `(c, m)` of border ↦ `t¹¹ * (c, m)`!
  let Idx := (Fin (2 * s - 1 + 1) × Fin 2) ⊕ (Fin (s + s) × Fin 2)
  let M : Matrix Idx Idx (RatFunc K) := genBorderedMat L w (2 * s - 1) 2 (s + s) anchor ind delta
  let wrOther : Fin 2 → V := fun b => if b = 0 then r₂ else r₁
  let U : Matrix Idx Idx (RatFunc K) := Matrix.of fun x y =>
    match x, y with
    | Sum.inl (i, b), Sum.inl (i', j) =>
        if i' = i then (t ^ 3)⁻¹ * (if j = 1 then 1 else w (wrOther b)) else 0
    | Sum.inr cm, Sum.inr cm' => if cm' = cm then t ^ 11 else 0
    | _, _ => 0
  -- Compute `(U * M * Uᵀ)` in all 4 blocks!
  have hU_mul : ∀ {α : Type} [Fintype α] (N : Matrix Idx α (RatFunc K)) (x : Idx) (y : α),
      (U * N) x y = match x with
        | Sum.inl (i, b) => (t ^ 3)⁻¹ * (N (Sum.inl (i, 1)) y + w (wrOther b) * N (Sum.inl (i, 0)) y)
        | Sum.inr cm => t ^ 11 * N (Sum.inr cm) y := by
    intro α _ N x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases x with
    | inl ib =>
      rcases ib with ⟨i, b⟩
      have hs2 : (∑ z : Fin (s + s) × Fin 2, U (Sum.inl (i, b)) (Sum.inr z) * N (Sum.inr z) y) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [U]
      rw [hs2, add_zero, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · rw [Fin.sum_univ_two]; simp [U]; ring
      · intro i' _ hne; exact Finset.sum_eq_zero fun j _ => by simp [U, hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    | inr cm =>
      have hs1 : (∑ z : Fin (2 * s - 1 + 1) × Fin 2, U (Sum.inr cm) (Sum.inl z) * N (Sum.inl z) y) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [U]
      rw [hs1, zero_add, Finset.sum_eq_single cm]
      · simp [U]
      · intro cm' _ hne; simp [U, hne]
      · intro h; exact absurd (Finset.mem_univ cm) h
  have hUMUT : ∀ x y : Idx,
      (U * M * Uᵀ) x y = match x, y with
        | Sum.inl (i₁, b₁), Sum.inl (i₂, b₂) =>
            (t ^ 6)⁻¹ * ∑ p : V, ∑ q : V,
              tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
                (w p + w q) ^ 3 * w p ^ i₁.1 * w q ^ i₂.1 *
                (w q + w (wrOther b₁)) * (w p + w (wrOther b₂))
        | Sum.inl (i, b), Sum.inr cm =>
            t ^ 8 * ∑ q : V,
              tourEntry (K := RatFunc K) (ind cm.1 q) * lagWt w q *
                (w q + w (anchor cm.1)) ^ 3 * w q ^ (i.1 + cm.2.1) *
                (w (anchor cm.1) + w (wrOther b))
        | Sum.inr cm, Sum.inl (i, b) =>
            t ^ 8 * ∑ q : V,
              tourEntry (K := RatFunc K) (ind cm.1 q) * lagWt w q *
                (w q + w (anchor cm.1)) ^ 3 * w q ^ (i.1 + cm.2.1) *
                (w (anchor cm.1) + w (wrOther b))
        | Sum.inr cm₁, Sum.inr cm₂ =>
            t ^ 22 * (tourEntry (K := RatFunc K) (delta cm₁.1 cm₂.1) *
              (w (anchor cm₁.1) + w (anchor cm₂.1)) ^ 3 *
              w (anchor cm₂.1) ^ cm₁.2.1 * w (anchor cm₁.1) ^ cm₂.2.1) := by
    intro x y
    -- Note `(U * M * Uᵀ) x y = (U * (U * Mᵀ)ᵀ) x y` or compute directly via `Matrix.mul_apply` on right!
    have hR : ∀ (N : Matrix Idx Idx (RatFunc K)) (a b : Idx),
        (N * Uᵀ) a b = match b with
          | Sum.inl (i₂, b₂) => (t ^ 3)⁻¹ * (N a (Sum.inl (i₂, 1)) + w (wrOther b₂) * N a (Sum.inl (i₂, 0)))
          | Sum.inr cm₂ => t ^ 11 * N a (Sum.inr cm₂) := fun N a b => by
      have := hU_mul Nᵀ b a
      have hT : (U * Nᵀ) b a = (N * Uᵀ) a b := by
        rw [← Matrix.transpose_apply (N * Uᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← hT, this]
      cases b <;> rfl
    rw [hR (U * M) x y]
    cases x with
    | inl ib₁ =>
      rcases ib₁ with ⟨i₁, b₁⟩
      cases y with
      | inl ib₂ =>
        rcases ib₂ with ⟨i₂, b₂⟩
        dsimp only
        rw [hU_mul M, hU_mul M]
        simp only [M, genBorderedMat, Matrix.fromBlocks_apply₁₁, boxBlock, Matrix.of_apply,
          Fin.val_zero, Fin.val_one, add_zero, zero_add]
        have ht6 : (t ^ 3)⁻¹ * (t ^ 3)⁻¹ = (t ^ 6)⁻¹ := by rw [← mul_inv, ← pow_add]
        calc
          (t ^ 3)⁻¹ * ((t ^ 3)⁻¹ * ((∑ p, ∑ q, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w p ^ (i₁.1 + 1) * w q ^ (1 + i₂.1)) +
              w (wrOther b₁) * (∑ p, ∑ q, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w p ^ (i₁.1 + 1) * w q ^ i₂.1)) +
            w (wrOther b₂) * ((t ^ 3)⁻¹ * ((∑ p, ∑ q, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w p ^ i₁.1 * w q ^ (1 + i₂.1)) +
              w (wrOther b₁) * (∑ p, ∑ q, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w p ^ i₁.1 * w q ^ i₂.1))))
            = ((t ^ 3)⁻¹ * (t ^ 3)⁻¹) *
                (((∑ p, ∑ q, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w p ^ (i₁.1 + 1) * w q ^ (1 + i₂.1)) +
                  w (wrOther b₁) * (∑ p, ∑ q, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w p ^ (i₁.1 + 1) * w q ^ i₂.1)) +
                w (wrOther b₂) * ((∑ p, ∑ q, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w p ^ i₁.1 * w q ^ (1 + i₂.1)) +
                  w (wrOther b₁) * (∑ p, ∑ q, tourEntry (L.adj p q) * lagWt w p * lagWt w q * (w p + w q) ^ 3 * w p ^ i₁.1 * w q ^ i₂.1))) := by ring
          _ = (t ^ 6)⁻¹ * _ := by
              rw [ht6]; congr 1
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
                rw [pow_succ, pow_add, pow_one]; ring
      | inr cm =>
        dsimp only
        rw [hU_mul M]
        simp only [M, genBorderedMat, Matrix.fromBlocks_apply₁₂, borderBlock, Matrix.of_apply,
          Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
        have ht8 : t ^ 11 * (t ^ 3)⁻¹ = t ^ 8 := by
          calc t ^ 11 * (t ^ 3)⁻¹ = t ^ 8 * (t ^ 3 * (t ^ 3)⁻¹) := by ring
            _ = t ^ 8 := by rw [mul_inv_cancel₀ (pow_ne_zero 3 ht_ne), mul_one]
        rw [← mul_assoc, ht8]; congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
    | inr cm =>
      cases y with
      | inl ib =>
        rcases ib with ⟨i, b⟩
        dsimp only
        rw [hU_mul M, hU_mul M]
        simp only [M, genBorderedMat, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
          borderBlock, Matrix.of_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
        have ht8 : (t ^ 3)⁻¹ * t ^ 11 = t ^ 8 := by
          calc (t ^ 3)⁻¹ * t ^ 11 = t ^ 8 * (t ^ 3 * (t ^ 3)⁻¹) := by ring
            _ = t ^ 8 := by rw [mul_inv_cancel₀ (pow_ne_zero 3 ht_ne), mul_one]
        calc
          (t ^ 3)⁻¹ * (t ^ 11 * (∑ q, tourEntry (ind cm.1 q) * lagWt w q * (w q + w (anchor cm.1)) ^ 3 * w q ^ (i.1 + cm.2.1) * w (anchor cm.1)) +
            w (wrOther b) * (t ^ 11 * (∑ q, tourEntry (ind cm.1 q) * lagWt w q * (w q + w (anchor cm.1)) ^ 3 * w q ^ (i.1 + cm.2.1))))
            = ((t ^ 3)⁻¹ * t ^ 11) * ((∑ q, tourEntry (ind cm.1 q) * lagWt w q * (w q + w (anchor cm.1)) ^ 3 * w q ^ (i.1 + cm.2.1) * w (anchor cm.1)) +
                w (wrOther b) * (∑ q, tourEntry (ind cm.1 q) * lagWt w q * (w q + w (anchor cm.1)) ^ 3 * w q ^ (i.1 + cm.2.1))) := by ring
          _ = t ^ 8 * _ := by
              rw [ht8]; congr 1
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => by ring
      | inr cm₂ =>
        dsimp only
        rw [hU_mul M]
        simp only [M, genBorderedMat, Matrix.fromBlocks_apply₂₂, cornerBlock, Matrix.of_apply]
        ring
  -- Now construct the explicit `Reg0 K` matrix `A : Matrix Idx Idx (Reg0 K)` with `U * M * Uᵀ = A.map subtype`!
  -- First, `boxEntryReg`: prove every `(p, q)` term in the box sum is `eps0 ^ 2 * regTerm`, so `eval0 = 0`!
  have hbox_reg : ∀ (i₁ i₂ : Fin (2 * s - 1 + 1)) (b₁ b₂ : Fin 2),
      ∃ r : Reg0 K, eval0 r = 0 ∧ (r : RatFunc K) = (U * M * Uᵀ) (Sum.inl (i₁, b₁)) (Sum.inl (i₂, b₂)) := by
    intro i₁ i₂ b₁ b₂
    rw [hUMUT]; dsimp only
    -- Helper: `(w v + w (wrOther b)) = t⁻⁴ * reg(v, b)` for EVERY `v : V` and `b : Fin 2`!
    have hshift : ∀ (v : V) (b : Fin 2), ∃ g : Reg0 K, w v + w (wrOther b) = (g : RatFunc K) * (t ^ 4)⁻¹ := fun v b => by
      by_cases h1 : v = r₁
      · subst h1
        fin_cases b
        · exact ⟨C0 (α₁ + α₂), hwr_diff⟩
        · exact ⟨0, by simp [wrOther, char2_add_self]⟩
      · by_cases h2 : v = r₂
        · subst h2
          fin_cases b
          · exact ⟨0, by simp [wrOther, char2_add_self]⟩
          · exact ⟨C0 (α₁ + α₂), by rw [add_comm]; exact hwr_diff⟩
        · fin_cases b
          · exact ⟨f₂ ⟨v, h1, h2⟩, hq_r₂ ⟨v, h1, h2⟩⟩
          · exact ⟨f₁ ⟨v, h1, h2⟩, hq_r₁ ⟨v, h1, h2⟩⟩
    -- Helper: `(w p + w q)^3` and `lagWt w p * w p^i`:
    -- Even cleaner: for EVERY `v : V` and `i < 2s`:
    --   - if `v ∈ R`: `lagWt w v * w v^i = t^8 * reg`
    --   - if `v ∈ {r₁, r₂}`: `lagWt w v * w v^i = t^(8*s + 16 - 4*i) * reg`, and `8*s + 16 - 4*i ≥ 20`!!
    -- WAIT A SECOND!! CHECK THAT!!
    -- Since `i ≤ 2s - 1`, `4 * i ≤ 8s - 4`, so `8s + 16 - 4*i ≥ 20`!
    -- Therefore for EVERY `v : V` (BOTH `R` AND `{r₁, r₂}`!!):
    --   - `lagWt w v * w v^i` is `t^8 * reg` if `v ∈ R`, and `t^20 * reg` if `v ∈ {r₁, r₂}`!
    --   - `(w p + w q)` is `reg` if `p, q ∈ R`, and `t⁻⁴ * reg` otherwise!
    -- CHECK THE EXPONENT OF `t` ON `(p, q)` IN ALL 3 CASES:
    --   - `p, q ∈ R`: `-6 + 8 + 8 + 0 - 4 - 4 = +2`!
    --   - one in `R`, one in `{r₁, r₂}`: `-6 + 8 + 20 - 12 - 4 - 4 = +2`!
    --   - both in `{r₁, r₂}`: `-6 + 20 + 20 - 12 - 4 - 4 = +14 ≥ +2`!
    -- **UNIFORM `O(t^2)` WITH ZERO CASE EXPLOSION!!**
    have hpow_R : ∀ (q : R) (i : Fin (2 * s - 1 + 1)),
        ∃ g : Reg0 K, lagWt w q.1 * w q.1 ^ i.1 = t ^ 8 * (g : RatFunc K) := fun q i =>
      ⟨lagRegR q * C0 (w0 q) ^ i.1, by rw [hlag_R q, hw_R q]; simp [mul_assoc]⟩
    have hpow_pole : ∀ (v : V) (_ : v = r₁ ∨ v = r₂) (i : Fin (2 * s - 1 + 1)),
        ∃ g : Reg0 K, lagWt w v * w v ^ i.1 = t ^ 20 * (g : RatFunc K) := fun v hv i => by
      have hi : 4 * i.1 + 20 ≤ 8 * s + 16 := by have := i.2; omega
      rcases hv with rfl | rfl
      · refine ⟨eps0 ^ (8 * s + 16 - 4 * i.1 - 20) * lagRegPole₁ * C0 α₁ ^ i.1, ?_⟩
        rw [hlag_r₁, hw_r₁, mul_pow, inv_pow, ← pow_mul]
        simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val]
        have hsplit : t ^ (8 * s + 16) = t ^ 20 * t ^ (8 * s + 16 - 4 * i.1 - 20) * t ^ (4 * i.1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hsplit]
        calc
          t ^ 20 * t ^ (8 * s + 16 - 4 * i.1 - 20) * t ^ (4 * i.1) * (lagRegPole₁ : RatFunc K) *
              ((C0 α₁ : RatFunc K) ^ i.1 * (t ^ (4 * i.1))⁻¹)
            = t ^ 20 * (t ^ (8 * s + 16 - 4 * i.1 - 20) * (lagRegPole₁ : RatFunc K) * (C0 α₁ : RatFunc K) ^ i.1) *
                (t ^ (4 * i.1) * (t ^ (4 * i.1))⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ ht_ne), mul_one]
      · refine ⟨eps0 ^ (8 * s + 16 - 4 * i.1 - 20) * lagRegPole₂ * C0 α₂ ^ i.1, ?_⟩
        rw [hlag_r₂, hw_r₂, mul_pow, inv_pow, ← pow_mul]
        simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val]
        have hsplit : t ^ (8 * s + 16) = t ^ 20 * t ^ (8 * s + 16 - 4 * i.1 - 20) * t ^ (4 * i.1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hsplit]
        calc
          t ^ 20 * t ^ (8 * s + 16 - 4 * i.1 - 20) * t ^ (4 * i.1) * (lagRegPole₂ : RatFunc K) *
              ((C0 α₂ : RatFunc K) ^ i.1 * (t ^ (4 * i.1))⁻¹)
            = t ^ 20 * (t ^ (8 * s + 16 - 4 * i.1 - 20) * (lagRegPole₂ : RatFunc K) * (C0 α₂ : RatFunc K) ^ i.1) *
                (t ^ (4 * i.1) * (t ^ (4 * i.1))⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ ht_ne), mul_one]
    have hdiff_reg : ∀ p q : V, (p ≠ r₁ ∧ p ≠ r₂ → q ≠ r₁ ∧ q ≠ r₂ → ∃ g : Reg0 K, w p + w q = g) ∧
        ∃ g : Reg0 K, w p + w q = (g : RatFunc K) * (t ^ 4)⁻¹ := fun p q => by
      constructor
      · intro hp hq
        exact ⟨C0 (w0 ⟨p, hp⟩ + w0 ⟨q, hq⟩), by rw [hw_R ⟨p, hp⟩, hw_R ⟨q, hq⟩, hC0_add, Subring.coe_add]⟩
      · by_cases hp1 : p = r₁
        · subst hp1; rw [add_comm]; simpa [wrOther] using hshift q 1
        · by_cases hp2 : p = r₂
          · subst hp2; rw [add_comm]; simpa [wrOther] using hshift q 0
          · by_cases hq1 : q = r₁
            · subst hq1; exact ⟨f₁ ⟨p, hp1, hp2⟩, hq_r₁ ⟨p, hp1, hp2⟩⟩
            · by_cases hq2 : q = r₂
              · subst hq2; exact ⟨f₂ ⟨p, hp1, hp2⟩, hq_r₂ ⟨p, hp1, hp2⟩⟩
              · refine ⟨eps0 ^ 4 * C0 (w0 ⟨p, hp1, hp2⟩ + w0 ⟨q, hq1, hq2⟩), ?_⟩
                rw [hw_R ⟨p, hp1, hp2⟩, hw_R ⟨q, hq1, hq2⟩, hC0_add]
                simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, Subring.coe_add]
                change (C0 (w0 ⟨p, hp1, hp2⟩) : RatFunc K) + C0 (w0 ⟨q, hq1, hq2⟩) =
                  t ^ 4 * ((C0 (w0 ⟨p, hp1, hp2⟩) : RatFunc K) + C0 (w0 ⟨q, hq1, hq2⟩)) * (t ^ 4)⁻¹
                rw [mul_comm (t ^ 4), mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 ht_ne), mul_one]
    have hterm : ∀ p q : V, ∃ r : Reg0 K, eval0 r = 0 ∧
        (r : RatFunc K) = (t ^ 6)⁻¹ * (tourEntry (K := RatFunc K) (L.adj p q) * lagWt w p * lagWt w q *
          (w p + w q) ^ 3 * w p ^ i₁.1 * w q ^ i₂.1 * (w q + w (wrOther b₁)) * (w p + w (wrOther b₂))) := fun p q => by
      rcases hshift q b₁ with ⟨gs1, hgs1⟩
      rcases hshift p b₂ with ⟨gs2, hgs2⟩
      have hte : (C0 (tourEntry (K := K) (L.adj p q)) : RatFunc K) = tourEntry (K := RatFunc K) (L.adj p q) := by
        rw [C0_val, tourEntry_map]
      by_cases hp : p = r₁ ∨ p = r₂
      · rcases hpow_pole p hp i₁ with ⟨gp, hgp⟩
        rcases (hdiff_reg p q).2 with ⟨gd, hgd⟩
        by_cases hq : q = r₁ ∨ q = r₂
        · rcases hpow_pole q hq i₂ with ⟨gq, hgq⟩
          refine ⟨eps0 ^ 14 * C0 (tourEntry (K := K) (L.adj p q)) * gp * gq * gd ^ 3 * gs1 * gs2,
            by simp [zero_pow (by decide : 14 ≠ 0)], ?_⟩
          simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hte]
          calc
            t ^ 14 * tourEntry (L.adj p q) * (gp : RatFunc K) * gq * gd ^ 3 * gs1 * gs2
              = (t ^ 6)⁻¹ * (tourEntry (L.adj p q) * (t ^ 20 * gp) * (t ^ 20 * gq) *
                  ((gd : RatFunc K) * (t ^ 4)⁻¹) ^ 3 * (gs1 * (t ^ 4)⁻¹) * (gs2 * (t ^ 4)⁻¹)) := by
                have hinv : (t ^ 6)⁻¹ * t ^ 20 * t ^ 20 * ((t ^ 4)⁻¹) ^ 3 * (t ^ 4)⁻¹ * (t ^ 4)⁻¹ = t ^ 14 := by
                  have h1 : t ^ 20 * t ^ 20 = t ^ 14 * (t ^ 6 * (t ^ 4) ^ 3 * t ^ 4 * t ^ 4) := by ring
                  have hne1 : t ^ 6 ≠ 0 := pow_ne_zero 6 ht_ne
                  have hne2 : (t ^ 4) ^ 3 ≠ 0 := pow_ne_zero 3 (pow_ne_zero 4 ht_ne)
                  have hne3 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht_ne
                  rw [inv_pow]
                  calc
                    (t ^ 6)⁻¹ * t ^ 20 * t ^ 20 * ((t ^ 4) ^ 3)⁻¹ * (t ^ 4)⁻¹ * (t ^ 4)⁻¹
                      = (t ^ 6)⁻¹ * (t ^ 20 * t ^ 20) * ((t ^ 4) ^ 3)⁻¹ * (t ^ 4)⁻¹ * (t ^ 4)⁻¹ := by ring
                    _ = t ^ 14 * ((t ^ 6)⁻¹ * t ^ 6) * (((t ^ 4) ^ 3)⁻¹ * (t ^ 4) ^ 3) *
                          ((t ^ 4)⁻¹ * t ^ 4) * ((t ^ 4)⁻¹ * t ^ 4) := by rw [h1]; ring
                    _ = t ^ 14 := by rw [inv_mul_cancel₀ hne1, inv_mul_cancel₀ hne2, inv_mul_cancel₀ hne3]; ring
                rw [mul_pow, ← hinv]; ring
            _ = _ := by rw [← hgp, ← hgq, ← hgd, ← hgs1, ← hgs2]; ring
        · push Not at hq
          rcases hpow_R ⟨q, hq⟩ i₂ with ⟨gq, hgq⟩
          refine ⟨eps0 ^ 2 * C0 (tourEntry (K := K) (L.adj p q)) * gp * gq * gd ^ 3 * gs1 * gs2,
            by simp [zero_pow (by decide : 2 ≠ 0)], ?_⟩
          simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hte]
          calc
            t ^ 2 * tourEntry (L.adj p q) * (gp : RatFunc K) * gq * gd ^ 3 * gs1 * gs2
              = (t ^ 6)⁻¹ * (tourEntry (L.adj p q) * (t ^ 20 * gp) * (t ^ 8 * gq) *
                  ((gd : RatFunc K) * (t ^ 4)⁻¹) ^ 3 * (gs1 * (t ^ 4)⁻¹) * (gs2 * (t ^ 4)⁻¹)) := by
                have hinv : (t ^ 6)⁻¹ * t ^ 20 * t ^ 8 * ((t ^ 4)⁻¹) ^ 3 * (t ^ 4)⁻¹ * (t ^ 4)⁻¹ = t ^ 2 := by
                  have h1 : t ^ 20 * t ^ 8 = t ^ 2 * (t ^ 6 * (t ^ 4) ^ 3 * t ^ 4 * t ^ 4) := by ring
                  have hne1 : t ^ 6 ≠ 0 := pow_ne_zero 6 ht_ne
                  have hne2 : (t ^ 4) ^ 3 ≠ 0 := pow_ne_zero 3 (pow_ne_zero 4 ht_ne)
                  have hne3 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht_ne
                  rw [inv_pow]
                  calc
                    (t ^ 6)⁻¹ * t ^ 20 * t ^ 8 * ((t ^ 4) ^ 3)⁻¹ * (t ^ 4)⁻¹ * (t ^ 4)⁻¹
                      = (t ^ 6)⁻¹ * (t ^ 20 * t ^ 8) * ((t ^ 4) ^ 3)⁻¹ * (t ^ 4)⁻¹ * (t ^ 4)⁻¹ := by ring
                    _ = t ^ 2 * ((t ^ 6)⁻¹ * t ^ 6) * (((t ^ 4) ^ 3)⁻¹ * (t ^ 4) ^ 3) *
                          ((t ^ 4)⁻¹ * t ^ 4) * ((t ^ 4)⁻¹ * t ^ 4) := by rw [h1]; ring
                    _ = t ^ 2 := by rw [inv_mul_cancel₀ hne1, inv_mul_cancel₀ hne2, inv_mul_cancel₀ hne3]; ring
                rw [mul_pow, ← hinv]; ring
            _ = _ := by rw [← hgp, ← hgq, ← hgd, ← hgs1, ← hgs2]; ring
      · push Not at hp
        rcases hpow_R ⟨p, hp⟩ i₁ with ⟨gp, hgp⟩
        by_cases hq : q = r₁ ∨ q = r₂
        · rcases hpow_pole q hq i₂ with ⟨gq, hgq⟩
          rcases (hdiff_reg p q).2 with ⟨gd, hgd⟩
          refine ⟨eps0 ^ 2 * C0 (tourEntry (K := K) (L.adj p q)) * gp * gq * gd ^ 3 * gs1 * gs2,
            by simp [zero_pow (by decide : 2 ≠ 0)], ?_⟩
          simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hte]
          calc
            t ^ 2 * tourEntry (L.adj p q) * (gp : RatFunc K) * gq * gd ^ 3 * gs1 * gs2
              = (t ^ 6)⁻¹ * (tourEntry (L.adj p q) * (t ^ 8 * gp) * (t ^ 20 * gq) *
                  ((gd : RatFunc K) * (t ^ 4)⁻¹) ^ 3 * (gs1 * (t ^ 4)⁻¹) * (gs2 * (t ^ 4)⁻¹)) := by
                have hinv : (t ^ 6)⁻¹ * t ^ 8 * t ^ 20 * ((t ^ 4)⁻¹) ^ 3 * (t ^ 4)⁻¹ * (t ^ 4)⁻¹ = t ^ 2 := by
                  have h1 : t ^ 8 * t ^ 20 = t ^ 2 * (t ^ 6 * (t ^ 4) ^ 3 * t ^ 4 * t ^ 4) := by ring
                  have hne1 : t ^ 6 ≠ 0 := pow_ne_zero 6 ht_ne
                  have hne2 : (t ^ 4) ^ 3 ≠ 0 := pow_ne_zero 3 (pow_ne_zero 4 ht_ne)
                  have hne3 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht_ne
                  rw [inv_pow]
                  calc
                    (t ^ 6)⁻¹ * t ^ 8 * t ^ 20 * ((t ^ 4) ^ 3)⁻¹ * (t ^ 4)⁻¹ * (t ^ 4)⁻¹
                      = (t ^ 6)⁻¹ * (t ^ 8 * t ^ 20) * ((t ^ 4) ^ 3)⁻¹ * (t ^ 4)⁻¹ * (t ^ 4)⁻¹ := by ring
                    _ = t ^ 2 * ((t ^ 6)⁻¹ * t ^ 6) * (((t ^ 4) ^ 3)⁻¹ * (t ^ 4) ^ 3) *
                          ((t ^ 4)⁻¹ * t ^ 4) * ((t ^ 4)⁻¹ * t ^ 4) := by rw [h1]; ring
                    _ = t ^ 2 := by rw [inv_mul_cancel₀ hne1, inv_mul_cancel₀ hne2, inv_mul_cancel₀ hne3]; ring
                rw [mul_pow, ← hinv]; ring
            _ = _ := by rw [← hgp, ← hgq, ← hgd, ← hgs1, ← hgs2]; ring
        · push Not at hq
          rcases hpow_R ⟨q, hq⟩ i₂ with ⟨gq, hgq⟩
          rcases (hdiff_reg p q).1 hp hq with ⟨gd, hgd⟩
          refine ⟨eps0 ^ 2 * C0 (tourEntry (K := K) (L.adj p q)) * gp * gq * gd ^ 3 * gs1 * gs2,
            by simp [zero_pow (by decide : 2 ≠ 0)], ?_⟩
          simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hte]
          calc
            t ^ 2 * tourEntry (L.adj p q) * (gp : RatFunc K) * gq * gd ^ 3 * gs1 * gs2
              = (t ^ 6)⁻¹ * (tourEntry (L.adj p q) * (t ^ 8 * gp) * (t ^ 8 * gq) *
                  (gd : RatFunc K) ^ 3 * (gs1 * (t ^ 4)⁻¹) * (gs2 * (t ^ 4)⁻¹)) := by
                have hinv : (t ^ 6)⁻¹ * t ^ 8 * t ^ 8 * (t ^ 4)⁻¹ * (t ^ 4)⁻¹ = t ^ 2 := by
                  have h1 : t ^ 8 * t ^ 8 = t ^ 2 * (t ^ 6 * t ^ 4 * t ^ 4) := by ring
                  have hne1 : t ^ 6 ≠ 0 := pow_ne_zero 6 ht_ne
                  have hne3 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht_ne
                  calc
                    (t ^ 6)⁻¹ * t ^ 8 * t ^ 8 * (t ^ 4)⁻¹ * (t ^ 4)⁻¹
                      = (t ^ 6)⁻¹ * (t ^ 8 * t ^ 8) * (t ^ 4)⁻¹ * (t ^ 4)⁻¹ := by ring
                    _ = t ^ 2 * ((t ^ 6)⁻¹ * t ^ 6) * ((t ^ 4)⁻¹ * t ^ 4) * ((t ^ 4)⁻¹ * t ^ 4) := by rw [h1]; ring
                    _ = t ^ 2 := by rw [inv_mul_cancel₀ hne1, inv_mul_cancel₀ hne3]; ring
                rw [← hinv]; ring
            _ = _ := by rw [← hgp, ← hgq, ← hgd, ← hgs1, ← hgs2]; ring
    refine ⟨∑ p : V, ∑ q : V, (hterm p q).choose, ?_, ?_⟩
    · simp only [map_sum]
      exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => (hterm p q).choose_spec.1
    · rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => (hterm p q).choose_spec.2
  -- Second, `corner_reg`: every corner entry is `O(t^2) → 0`!
  have hcorner_reg : ∀ cm₁ cm₂ : Fin (s + s) × Fin 2,
      ∃ r : Reg0 K, eval0 r = 0 ∧ (r : RatFunc K) = (U * M * Uᵀ) (Sum.inr cm₁) (Sum.inr cm₂) := by
    intro cm₁ cm₂
    rw [hUMUT]; dsimp only
    have hte : (C0 (tourEntry (K := K) (delta cm₁.1 cm₂.1)) : RatFunc K) =
        tourEntry (K := RatFunc K) (delta cm₁.1 cm₂.1) := by rw [C0_val, tourEntry_map]
    by_cases hsame : anchor cm₁.1 = anchor cm₂.1
    · exact ⟨0, map_zero _, by rw [hsame, char2_add_self]; simp⟩
    · have hanc_val : ∀ c : Fin (s + s), ∃ α : K, w (anchor c) = (C0 α : RatFunc K) * (t ^ 4)⁻¹ := fun c => by
        induction c using Fin.addCases with
        | left _ => exact ⟨α₁, by simp only [anchor, Fin.addCases_left]; exact hw_r₁⟩
        | right _ => exact ⟨α₂, by simp only [anchor, Fin.addCases_right]; exact hw_r₂⟩
      rcases hanc_val cm₁.1 with ⟨a₁, ha₁⟩
      rcases hanc_val cm₂.1 with ⟨a₂, ha₂⟩
      have hm12 : 4 * cm₁.2.1 + 4 * cm₂.2.1 + 2 ≤ 10 := by have := cm₁.2.2; have := cm₂.2.2; omega
      refine ⟨eps0 ^ (10 - 4 * cm₁.2.1 - 4 * cm₂.2.1) *
          C0 (tourEntry (K := K) (delta cm₁.1 cm₂.1) * (a₁ + a₂) ^ 3 * a₂ ^ cm₁.2.1 * a₁ ^ cm₂.2.1),
        by rw [map_mul, map_pow, eval0_eps0, zero_pow (by omega), zero_mul], ?_⟩
      simp only [Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hC0_mul, hC0_pow, hC0_add,
        Subring.coe_add, hte, ha₁, ha₂]
      rw [← add_mul, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have hpow : t ^ 22 = t ^ (10 - 4 * cm₁.2.1 - 4 * cm₂.2.1) *
          (t ^ (4 * 3) * t ^ (4 * cm₁.2.1) * t ^ (4 * cm₂.2.1)) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      change t ^ (10 - 4 * cm₁.2.1 - 4 * cm₂.2.1) *
          (tourEntry (delta cm₁.1 cm₂.1) * ((C0 a₁ : RatFunc K) + C0 a₂) ^ 3 * (C0 a₂) ^ cm₁.2.1 * (C0 a₁) ^ cm₂.2.1) = _
      rw [hpow]
      have hne1 : t ^ (4 * 3) ≠ 0 := pow_ne_zero _ ht_ne
      have hne2 : t ^ (4 * cm₁.2.1) ≠ 0 := pow_ne_zero _ ht_ne
      have hne3 : t ^ (4 * cm₂.2.1) ≠ 0 := pow_ne_zero _ ht_ne
      calc
        t ^ (10 - 4 * cm₁.2.1 - 4 * cm₂.2.1) *
            (tourEntry (delta cm₁.1 cm₂.1) * ((C0 a₁ : RatFunc K) + C0 a₂) ^ 3 * (C0 a₂) ^ cm₁.2.1 * (C0 a₁) ^ cm₂.2.1)
          = t ^ (10 - 4 * cm₁.2.1 - 4 * cm₂.2.1) *
              (tourEntry (delta cm₁.1 cm₂.1) * ((C0 a₁ : RatFunc K) + C0 a₂) ^ 3 * (C0 a₂) ^ cm₁.2.1 * (C0 a₁) ^ cm₂.2.1) *
              (t ^ (4 * 3) * (t ^ (4 * 3))⁻¹) * (t ^ (4 * cm₁.2.1) * (t ^ (4 * cm₁.2.1))⁻¹) *
              (t ^ (4 * cm₂.2.1) * (t ^ (4 * cm₂.2.1))⁻¹) := by
                rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2, mul_inv_cancel₀ hne3]; ring
        _ = _ := by ring
  -- Third, `border_reg`: exact `Reg0 K` element for `(box (i, b), border (c, m))` evaluating to `diag(c₁ H₁, c₂ H₂)`!
  let c₁ : K := α₁ ^ 2 * α₂⁻¹ * (α₁ + α₂)
  let c₂ : K := α₂ ^ 2 * α₁⁻¹ * (α₁ + α₂)
  have hc₁_ne : c₁ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα₁) (inv_ne_zero hα₂)) hα₁₂_add
  have hc₂_ne : c₂ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα₂) (inv_ne_zero hα₁)) hα₁₂_add
  let L_lim : Matrix (Fin (2 * s - 1 + 1) × Fin 2) (Fin (s + s) × Fin 2) K :=
    Matrix.of fun ib cm =>
      Fin.addCases
        (fun c => if ib.2 = 0 then c₁ * ∑ q : R, tourEntry (K := K) (ind (Fin.castAdd s c) q.1) *
            lagWt w0 q * w0 q ^ (ib.1.1 + cm.2.1) else 0)
        (fun c => if ib.2 = 1 then c₂ * ∑ q : R, tourEntry (K := K) (ind (Fin.natAdd s c) q.1) *
            lagWt w0 q * w0 q ^ (ib.1.1 + cm.2.1) else 0)
        cm.1
  have hborder_reg : ∀ (ib : Fin (2 * s - 1 + 1) × Fin 2) (cm : Fin (s + s) × Fin 2),
      ∃ r : Reg0 K, eval0 r = L_lim ib cm ∧ (r : RatFunc K) = (U * M * Uᵀ) (Sum.inl ib) (Sum.inr cm) := by
    intro ⟨i, b⟩ ⟨c, m⟩
    rw [hUMUT]; dsimp only
    have him : 4 * (i.1 + m.1) + 8 ≤ 8 * s + 16 := by have := i.2; have := m.2; omega
    induction c using Fin.addCases with
    | left c₀ =>
      have hanc : anchor (Fin.castAdd s c₀) = r₁ := Fin.addCases_left c₀
      rw [hanc]
      fin_cases b
      · -- `b = 0`: `wrOther 0 = r₂`, diagonal block `c₁ * H₁`!
        have hwoth : wrOther ⟨0, by decide⟩ = r₂ := rfl
        rw [hwoth, hsum_V]
        -- `q = r₁` term vanishes (`(w r₁ + w r₁)^3 = 0`)!
        have hr1_0 : tourEntry (K := RatFunc K) (ind (Fin.castAdd s c₀) r₁) * lagWt w r₁ *
            (w r₁ + w r₁) ^ 3 * w r₁ ^ (i.1 + m.1) * (w r₁ + w r₂) = 0 := by
          rw [char2_add_self]; simp
        -- `q = r₂` term is `O(t^8) → 0`!
        let r2Reg : Reg0 K :=
          eps0 ^ (8 * s + 8 - 4 * (i.1 + m.1)) * C0 (tourEntry (K := K) (ind (Fin.castAdd s c₀) r₂)) *
            lagRegPole₂ * C0 (α₁ + α₂) ^ 4 * C0 α₂ ^ (i.1 + m.1)
        have hr2_val : (r2Reg : RatFunc K) =
            t ^ 8 * (tourEntry (K := RatFunc K) (ind (Fin.castAdd s c₀) r₂) * lagWt w r₂ *
              (w r₂ + w r₁) ^ 3 * w r₂ ^ (i.1 + m.1) * (w r₁ + w r₂)) := by
          have hte : (C0 (tourEntry (K := K) (ind (Fin.castAdd s c₀) r₂)) : RatFunc K) =
              tourEntry (K := RatFunc K) (ind (Fin.castAdd s c₀) r₂) := by rw [C0_val, tourEntry_map]
          simp only [r2Reg, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hte]
          rw [hlag_r₂, add_comm (w r₂) (w r₁), hwr_diff, hw_r₂, mul_pow, mul_pow, inv_pow, inv_pow,
            ← pow_mul, ← pow_mul]
          have hpow : t ^ 8 * t ^ (8 * s + 16) =
              t ^ (8 * s + 8 - 4 * (i.1 + m.1)) * (t ^ (4 * 3) * t ^ (4 * (i.1 + m.1)) * t ^ 4) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          have hne1 : t ^ (4 * 3) ≠ 0 := pow_ne_zero _ ht_ne
          have hne2 : t ^ (4 * (i.1 + m.1)) ≠ 0 := pow_ne_zero _ ht_ne
          have hne3 : t ^ 4 ≠ 0 := pow_ne_zero _ ht_ne
          calc
            t ^ (8 * s + 8 - 4 * (i.1 + m.1)) * tourEntry (ind (Fin.castAdd s c₀) r₂) *
                (lagRegPole₂ : RatFunc K) * (C0 (α₁ + α₂)) ^ 4 * (C0 α₂) ^ (i.1 + m.1)
              = (t ^ (8 * s + 8 - 4 * (i.1 + m.1)) * (t ^ (4 * 3) * t ^ (4 * (i.1 + m.1)) * t ^ 4)) *
                  (tourEntry (ind (Fin.castAdd s c₀) r₂) * (lagRegPole₂ : RatFunc K) *
                    ((C0 (α₁ + α₂)) ^ 3 * (t ^ (4 * 3))⁻¹) * ((C0 α₂) ^ (i.1 + m.1) * (t ^ (4 * (i.1 + m.1)))⁻¹) *
                    (C0 (α₁ + α₂) * (t ^ 4)⁻¹)) := by
                  have hcan : (t ^ (4 * 3) * (t ^ (4 * 3))⁻¹) * (t ^ (4 * (i.1 + m.1)) * (t ^ (4 * (i.1 + m.1)))⁻¹) *
                      (t ^ 4 * (t ^ 4)⁻¹) = 1 := by
                    rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2, mul_inv_cancel₀ hne3]; ring
                  calc
                    _ = t ^ (8 * s + 8 - 4 * (i.1 + m.1)) * tourEntry (ind (Fin.castAdd s c₀) r₂) *
                          (lagRegPole₂ : RatFunc K) * (C0 (α₁ + α₂)) ^ 4 * (C0 α₂) ^ (i.1 + m.1) * 1 := by ring
                    _ = _ := by rw [← hcan]; ring
            _ = _ := by rw [← hpow]; ring
        have hr2_ev : eval0 r2Reg = 0 := by
          simp only [r2Reg, map_mul, map_pow, eval0_eps0, zero_pow (by omega : 8 * s + 8 - 4 * (i.1 + m.1) ≠ 0),
            zero_mul]
        -- `q ∈ R` sum: `C0 (tourEntry * lagWt w0 q * w0 q^(i+m) * (α₁ + α₂)) * invReg0 (f₂ q) * (f₁ q)^2`!
        let qReg : R → Reg0 K := fun q =>
          C0 (tourEntry (K := K) (ind (Fin.castAdd s c₀) q.1) * lagWt w0 q * w0 q ^ (i.1 + m.1) * (α₁ + α₂)) *
            invReg0 (f₂ q) (hf₂_ne q) * f₁ q ^ 2
        have hq_val : ∀ q : R, (qReg q : RatFunc K) =
            t ^ 8 * (tourEntry (K := RatFunc K) (ind (Fin.castAdd s c₀) q.1) * lagWt w q.1 *
              (w q.1 + w r₁) ^ 3 * w q.1 ^ (i.1 + m.1) * (w r₁ + w r₂)) := fun q => by
          have hte : (C0 (tourEntry (K := K) (ind (Fin.castAdd s c₀) q.1)) : RatFunc K) =
              tourEntry (K := RatFunc K) (ind (Fin.castAdd s c₀) q.1) := by rw [C0_val, tourEntry_map]
          rw [hlag_R q, hq_r₁ q, hw_R q, hwr_diff]
          simp only [qReg, lagRegR, hC0_mul, hC0_pow, Subring.coe_mul, SubmonoidClass.coe_pow, invReg0_val, hte]
          have hcan1 : (f₁ q : RatFunc K)⁻¹ * (f₁ q : RatFunc K) = 1 :=
            inv_mul_cancel₀ (fun h => hf₁_ne q (by have : f₁ q = 0 := Subtype.ext h; rw [this, map_zero]))
          have hcan2 : t ^ 8 * t ^ 8 * ((t ^ 4)⁻¹) ^ 3 * (t ^ 4)⁻¹ = 1 := by
            rw [inv_pow, ← pow_mul]
            have h1 : t ^ 8 * t ^ 8 = t ^ (4 * 3) * t ^ 4 := by ring
            rw [h1]
            have hne1 : t ^ (4 * 3) ≠ 0 := pow_ne_zero _ ht_ne
            have hne2 : t ^ 4 ≠ 0 := pow_ne_zero _ ht_ne
            calc
              t ^ (4 * 3) * t ^ 4 * (t ^ (4 * 3))⁻¹ * (t ^ 4)⁻¹
                = (t ^ (4 * 3) * (t ^ (4 * 3))⁻¹) * (t ^ 4 * (t ^ 4)⁻¹) := by ring
              _ = 1 := by rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2, mul_one]
          rw [mul_pow]
          calc
            tourEntry (ind (Fin.castAdd s c₀) q.1) * (C0 (lagWt w0 q) : RatFunc K) * (C0 (w0 q)) ^ (i.1 + m.1) *
                C0 (α₁ + α₂) * (f₂ q : RatFunc K)⁻¹ * (f₁ q) ^ 2
              = tourEntry (ind (Fin.castAdd s c₀) q.1) * (C0 (lagWt w0 q) : RatFunc K) * (C0 (w0 q)) ^ (i.1 + m.1) *
                  C0 (α₁ + α₂) * (f₂ q : RatFunc K)⁻¹ * (f₁ q) ^ 2 * 1 * 1 := by ring
            _ = tourEntry (ind (Fin.castAdd s c₀) q.1) * (C0 (lagWt w0 q) : RatFunc K) * (C0 (w0 q)) ^ (i.1 + m.1) *
                  C0 (α₁ + α₂) * (f₂ q : RatFunc K)⁻¹ * (f₁ q) ^ 2 * ((f₁ q : RatFunc K)⁻¹ * f₁ q) *
                  (t ^ 8 * t ^ 8 * ((t ^ 4)⁻¹) ^ 3 * (t ^ 4)⁻¹) := by rw [hcan1, hcan2]
            _ = _ := by ring
        refine ⟨r2Reg + ∑ q : R, qReg q, ?_, ?_⟩
        · rw [map_add, hr2_ev, zero_add, map_sum]
          simp only [L_lim, Matrix.of_apply, Fin.addCases_left, Fin.mk_zero, ↓reduceIte, c₁, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by
            simp only [qReg, map_mul, map_pow, eval0_C0, eval0_invReg0, hf₁_ev, hf₂_ev]; ring
        · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, hr1_0, zero_add, mul_add,
            hr2_val, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun q _ => hq_val q
      · -- `b = 1`: `wrOther 1 = r₁`, identically `0`!
        refine ⟨0, ?_, ?_⟩
        · simp [L_lim, Fin.addCases_left]
        · have hwoth : wrOther ⟨1, by decide⟩ = r₁ := rfl
          rw [hwoth, char2_add_self]; simp
    | right c₀ =>
      have hanc : anchor (Fin.natAdd s c₀) = r₂ := Fin.addCases_right c₀
      rw [hanc]
      fin_cases b
      · -- `b = 0`: `wrOther 0 = r₂`, identically `0`!
        refine ⟨0, ?_, ?_⟩
        · simp only [L_lim, Matrix.of_apply, Fin.addCases_right, map_zero]
          simp
        · have hwoth : wrOther ⟨0, by decide⟩ = r₂ := rfl
          rw [hwoth, char2_add_self]; simp
      · -- `b = 1`: `wrOther 1 = r₁`, diagonal block `c₂ * H₂`!
        have hwoth : wrOther ⟨1, by decide⟩ = r₁ := rfl
        rw [hwoth, hsum_V]
        have hr2_0 : tourEntry (K := RatFunc K) (ind (Fin.natAdd s c₀) r₂) * lagWt w r₂ *
            (w r₂ + w r₂) ^ 3 * w r₂ ^ (i.1 + m.1) * (w r₂ + w r₁) = 0 := by
          rw [char2_add_self]; simp
        let r1Reg : Reg0 K :=
          eps0 ^ (8 * s + 8 - 4 * (i.1 + m.1)) * C0 (tourEntry (K := K) (ind (Fin.natAdd s c₀) r₁)) *
            lagRegPole₁ * C0 (α₁ + α₂) ^ 4 * C0 α₁ ^ (i.1 + m.1)
        have hr1_val : (r1Reg : RatFunc K) =
            t ^ 8 * (tourEntry (K := RatFunc K) (ind (Fin.natAdd s c₀) r₁) * lagWt w r₁ *
              (w r₁ + w r₂) ^ 3 * w r₁ ^ (i.1 + m.1) * (w r₂ + w r₁)) := by
          have hte : (C0 (tourEntry (K := K) (ind (Fin.natAdd s c₀) r₁)) : RatFunc K) =
              tourEntry (K := RatFunc K) (ind (Fin.natAdd s c₀) r₁) := by rw [C0_val, tourEntry_map]
          simp only [r1Reg, Subring.coe_mul, SubmonoidClass.coe_pow, eps0_val, hte]
          rw [hlag_r₁, add_comm (w r₂) (w r₁), hwr_diff, hw_r₁, mul_pow, mul_pow, inv_pow, inv_pow,
            ← pow_mul, ← pow_mul]
          have hpow : t ^ 8 * t ^ (8 * s + 16) =
              t ^ (8 * s + 8 - 4 * (i.1 + m.1)) * (t ^ (4 * 3) * t ^ (4 * (i.1 + m.1)) * t ^ 4) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          have hne1 : t ^ (4 * 3) ≠ 0 := pow_ne_zero _ ht_ne
          have hne2 : t ^ (4 * (i.1 + m.1)) ≠ 0 := pow_ne_zero _ ht_ne
          have hne3 : t ^ 4 ≠ 0 := pow_ne_zero _ ht_ne
          calc
            t ^ (8 * s + 8 - 4 * (i.1 + m.1)) * tourEntry (ind (Fin.natAdd s c₀) r₁) *
                (lagRegPole₁ : RatFunc K) * (C0 (α₁ + α₂)) ^ 4 * (C0 α₁) ^ (i.1 + m.1)
              = (t ^ (8 * s + 8 - 4 * (i.1 + m.1)) * (t ^ (4 * 3) * t ^ (4 * (i.1 + m.1)) * t ^ 4)) *
                  (tourEntry (ind (Fin.natAdd s c₀) r₁) * (lagRegPole₁ : RatFunc K) *
                    ((C0 (α₁ + α₂)) ^ 3 * (t ^ (4 * 3))⁻¹) * ((C0 α₁) ^ (i.1 + m.1) * (t ^ (4 * (i.1 + m.1)))⁻¹) *
                    (C0 (α₁ + α₂) * (t ^ 4)⁻¹)) := by
                  have hcan : (t ^ (4 * 3) * (t ^ (4 * 3))⁻¹) * (t ^ (4 * (i.1 + m.1)) * (t ^ (4 * (i.1 + m.1)))⁻¹) *
                      (t ^ 4 * (t ^ 4)⁻¹) = 1 := by
                    rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2, mul_inv_cancel₀ hne3]; ring
                  calc
                    _ = t ^ (8 * s + 8 - 4 * (i.1 + m.1)) * tourEntry (ind (Fin.natAdd s c₀) r₁) *
                          (lagRegPole₁ : RatFunc K) * (C0 (α₁ + α₂)) ^ 4 * (C0 α₁) ^ (i.1 + m.1) * 1 := by ring
                    _ = _ := by rw [← hcan]; ring
            _ = _ := by rw [← hpow]; ring
        have hr1_ev : eval0 r1Reg = 0 := by
          simp only [r1Reg, map_mul, map_pow, eval0_eps0, zero_pow (by omega : 8 * s + 8 - 4 * (i.1 + m.1) ≠ 0),
            zero_mul]
        let qReg : R → Reg0 K := fun q =>
          C0 (tourEntry (K := K) (ind (Fin.natAdd s c₀) q.1) * lagWt w0 q * w0 q ^ (i.1 + m.1) * (α₁ + α₂)) *
            invReg0 (f₁ q) (hf₁_ne q) * f₂ q ^ 2
        have hq_val : ∀ q : R, (qReg q : RatFunc K) =
            t ^ 8 * (tourEntry (K := RatFunc K) (ind (Fin.natAdd s c₀) q.1) * lagWt w q.1 *
              (w q.1 + w r₂) ^ 3 * w q.1 ^ (i.1 + m.1) * (w r₂ + w r₁)) := fun q => by
          have hte : (C0 (tourEntry (K := K) (ind (Fin.natAdd s c₀) q.1)) : RatFunc K) =
              tourEntry (K := RatFunc K) (ind (Fin.natAdd s c₀) q.1) := by rw [C0_val, tourEntry_map]
          rw [hlag_R q, hq_r₂ q, hw_R q, add_comm (w r₂) (w r₁), hwr_diff]
          simp only [qReg, lagRegR, hC0_mul, hC0_pow, Subring.coe_mul, SubmonoidClass.coe_pow, invReg0_val, hte]
          have hcan1 : (f₂ q : RatFunc K)⁻¹ * (f₂ q : RatFunc K) = 1 :=
            inv_mul_cancel₀ (fun h => hf₂_ne q (by have : f₂ q = 0 := Subtype.ext h; rw [this, map_zero]))
          have hcan2 : t ^ 8 * t ^ 8 * ((t ^ 4)⁻¹) ^ 3 * (t ^ 4)⁻¹ = 1 := by
            rw [inv_pow, ← pow_mul]
            have h1 : t ^ 8 * t ^ 8 = t ^ (4 * 3) * t ^ 4 := by ring
            rw [h1]
            have hne1 : t ^ (4 * 3) ≠ 0 := pow_ne_zero _ ht_ne
            have hne2 : t ^ 4 ≠ 0 := pow_ne_zero _ ht_ne
            calc
              t ^ (4 * 3) * t ^ 4 * (t ^ (4 * 3))⁻¹ * (t ^ 4)⁻¹
                = (t ^ (4 * 3) * (t ^ (4 * 3))⁻¹) * (t ^ 4 * (t ^ 4)⁻¹) := by ring
              _ = 1 := by rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2, mul_one]
          rw [mul_pow]
          calc
            tourEntry (ind (Fin.natAdd s c₀) q.1) * (C0 (lagWt w0 q) : RatFunc K) * (C0 (w0 q)) ^ (i.1 + m.1) *
                C0 (α₁ + α₂) * (f₁ q : RatFunc K)⁻¹ * (f₂ q) ^ 2
              = tourEntry (ind (Fin.natAdd s c₀) q.1) * (C0 (lagWt w0 q) : RatFunc K) * (C0 (w0 q)) ^ (i.1 + m.1) *
                  C0 (α₁ + α₂) * (f₁ q : RatFunc K)⁻¹ * (f₂ q) ^ 2 * 1 * 1 := by ring
            _ = tourEntry (ind (Fin.natAdd s c₀) q.1) * (C0 (lagWt w0 q) : RatFunc K) * (C0 (w0 q)) ^ (i.1 + m.1) *
                  C0 (α₁ + α₂) * (f₁ q : RatFunc K)⁻¹ * (f₂ q) ^ 2 * ((f₂ q : RatFunc K)⁻¹ * f₂ q) *
                  (t ^ 8 * t ^ 8 * ((t ^ 4)⁻¹) ^ 3 * (t ^ 4)⁻¹) := by rw [hcan1, hcan2]
            _ = _ := by ring
        refine ⟨r1Reg + ∑ q : R, qReg q, ?_, ?_⟩
        · rw [map_add, hr1_ev, zero_add, map_sum]
          simp only [L_lim, Matrix.of_apply, Fin.addCases_right, Fin.mk_one, ↓reduceIte, c₂, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by
            simp only [qReg, map_mul, map_pow, eval0_C0, eval0_invReg0, hf₁_ev, hf₂_ev]; ring
        · rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, hr2_0, add_zero, mul_add,
            hr1_val, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun q _ => hq_val q
  -- Assemble the full `Reg0 K` matrix `A : Matrix Idx Idx (Reg0 K)`!
  let A : Matrix Idx Idx (Reg0 K) := Matrix.of fun x y =>
    match x, y with
    | Sum.inl (i₁, b₁), Sum.inl (i₂, b₂) => (hbox_reg i₁ i₂ b₁ b₂).choose
    | Sum.inl ib, Sum.inr cm => (hborder_reg ib cm).choose
    | Sum.inr cm, Sum.inl ib => (hborder_reg ib cm).choose
    | Sum.inr cm₁, Sum.inr cm₂ => (hcorner_reg cm₁ cm₂).choose
  have hscaled : U * M * Uᵀ = A.map (Reg0 K).subtype := by
    ext x y
    cases x with
    | inl ib₁ =>
      cases y with
      | inl ib₂ => exact ((hbox_reg ib₁.1 ib₂.1 ib₁.2 ib₂.2).choose_spec.2).symm
      | inr cm => exact ((hborder_reg ib₁ cm).choose_spec.2).symm
    | inr cm =>
      cases y with
      | inl ib =>
        have hsymm : (U * M * Uᵀ) (Sum.inr cm) (Sum.inl ib) = (U * M * Uᵀ) (Sum.inl ib) (Sum.inr cm) := by
          rw [hUMUT, hUMUT]
        rw [hsymm]
        exact ((hborder_reg ib cm).choose_spec.2).symm
      | inr cm₂ => exact ((hcorner_reg cm cm₂).choose_spec.2).symm
  -- Evaluate `A.map eval0 = fromBlocks 0 L_lim L_limᵀ 0`, whose determinant is `(det L_lim_sq)^2 ≠ 0`!
  have hA_ev : A.map eval0 = Matrix.fromBlocks 0 L_lim L_limᵀ 0 := by
    ext x y
    cases x with
    | inl ib₁ =>
      cases y with
      | inl ib₂ => exact (hbox_reg ib₁.1 ib₂.1 ib₁.2 ib₂.2).choose_spec.1
      | inr cm => exact (hborder_reg ib₁ cm).choose_spec.1
    | inr cm =>
      cases y with
      | inl ib => exact (hborder_reg ib cm).choose_spec.1
      | inr cm₂ => exact (hcorner_reg cm cm₂).choose_spec.1
  -- Reindex `L_lim` to block-diagonal `fromBlocks (c₁ • HmatSq w0 2 E₁) 0 0 (c₂ • HmatSq w0 2 E₂)`!
  let eRow : (Fin (2 * s - 1 + 1) × Fin 2) ≃ (Fin (s * 2) ⊕ Fin (s * 2)) :=
    { toFun := fun ib => if ib.2 = 0 then Sum.inl (finCongr (by omega) ib.1) else Sum.inr (finCongr (by omega) ib.1)
      invFun := fun
        | Sum.inl i => (finCongr (by omega) i, 0)
        | Sum.inr i => (finCongr (by omega) i, 1)
      left_inv := fun ⟨i, b⟩ => by
        fin_cases b <;> simp
      right_inv := fun x => by
        cases x <;> simp }
  let eCol : (Fin (s + s) × Fin 2) ≃ (Fin (s * 2) ⊕ Fin (s * 2)) :=
    { toFun := fun cm =>
        Fin.addCases (fun c => Sum.inl (finProdFinEquiv (c, cm.2)))
                     (fun c => Sum.inr (finProdFinEquiv (c, cm.2))) cm.1
      invFun := fun
        | Sum.inl j => let cm := finProdFinEquiv.symm j; (Fin.castAdd s cm.1, cm.2)
        | Sum.inr j => let cm := finProdFinEquiv.symm j; (Fin.natAdd s cm.1, cm.2)
      left_inv := fun ⟨c, m⟩ => by
        induction c using Fin.addCases with
        | left c₀ => simp only [Fin.addCases_left, Equiv.symm_apply_apply]
        | right c₀ => simp only [Fin.addCases_right, Equiv.symm_apply_apply]
      right_inv := fun x => by
        cases x with
        | inl j => simp only [Fin.addCases_left, Prod.mk.eta, Equiv.apply_symm_apply]
        | inr j => simp only [Fin.addCases_right, Prod.mk.eta, Equiv.apply_symm_apply] }
  let L_blk : Matrix (Fin (s * 2) ⊕ Fin (s * 2)) (Fin (s * 2) ⊕ Fin (s * 2)) K :=
    Matrix.fromBlocks
      (c₁ • HmatSq w0 2 (fun c q => ind (Fin.castAdd s c) q.1)) 0
      0 (c₂ • HmatSq w0 2 (fun c q => ind (Fin.natAdd s c) q.1))
  have hL_eq : L_lim.reindex eRow eCol = L_blk := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, L_lim, Matrix.of_apply, eRow, eCol,
          Equiv.coe_fn_symm_mk, Fin.addCases_left, ↓reduceIte, L_blk, Matrix.fromBlocks_apply₁₁,
          Matrix.smul_apply, smul_eq_mul, HmatSq, Hmat, Equiv.refl_symm, Equiv.refl_apply]
        rfl
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, L_lim, Matrix.of_apply, eRow, eCol,
          Equiv.coe_fn_symm_mk, Fin.addCases_right, L_blk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        simp
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, L_lim, Matrix.of_apply, eRow, eCol,
          Equiv.coe_fn_symm_mk, Fin.addCases_left, L_blk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        simp
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, L_lim, Matrix.of_apply, eRow, eCol,
          Equiv.coe_fn_symm_mk, Fin.addCases_right, ↓reduceIte, L_blk, Matrix.fromBlocks_apply₂₂,
          Matrix.smul_apply, smul_eq_mul, HmatSq, Hmat, Equiv.refl_symm, Equiv.refl_apply]
        rfl
  have hL_det : L_blk.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_smul]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₁_ne) hH₁) (mul_ne_zero (pow_ne_zero _ hc₂_ne) hH₂)
  -- Swap row blocks of `fromBlocks 0 L_lim L_limᵀ 0` (char 2: sign = 1) to get `fromBlocks L_limᵀ 0 0 L_lim`!
  have hA_det0 : (A.map eval0).det ≠ 0 := by
    rw [hA_ev]
    let eAll1 : Idx ≃ ((Fin (s * 2) ⊕ Fin (s * 2)) ⊕ (Fin (s * 2) ⊕ Fin (s * 2))) :=
      Equiv.sumCongr eRow eCol
    have hre1 : ((Matrix.fromBlocks (0 : Matrix _ _ K) L_lim L_limᵀ 0).reindex eAll1 eAll1).det =
        (Matrix.fromBlocks (0 : Matrix _ _ K) L_lim L_limᵀ 0).det :=
      Matrix.det_reindex_self eAll1 _
    have hblk_eq : (Matrix.fromBlocks (0 : Matrix _ _ K) L_lim L_limᵀ 0).reindex eAll1 eAll1 =
        Matrix.fromBlocks 0 L_blk L_blkᵀ 0 := by
      ext x y
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          change Matrix.fromBlocks (0 : Matrix _ _ K) L_lim L_limᵀ 0 (Sum.inl (eRow.symm a)) (Sum.inl (eRow.symm b)) = 0
          simp
        | inr b =>
          have h := congrFun (congrFun hL_eq a) b
          rw [Matrix.reindex_apply, Matrix.submatrix_apply] at h ⊢
          change Matrix.fromBlocks (0 : Matrix _ _ K) L_lim L_limᵀ 0 (Sum.inl (eRow.symm a)) (Sum.inr (eCol.symm b)) = L_blk a b
          simpa using h
      | inr a =>
        cases y with
        | inl b =>
          have h := congrFun (congrFun hL_eq b) a
          rw [Matrix.reindex_apply, Matrix.submatrix_apply] at h ⊢
          change Matrix.fromBlocks (0 : Matrix _ _ K) L_lim L_limᵀ 0 (Sum.inr (eCol.symm a)) (Sum.inl (eRow.symm b)) = L_blk b a
          simpa using h
        | inr b =>
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          change Matrix.fromBlocks (0 : Matrix _ _ K) L_lim L_limᵀ 0 (Sum.inr (eCol.symm a)) (Sum.inr (eCol.symm b)) = 0
          simp
    rw [← hre1, hblk_eq, det_fromBlocks_offdiag_char2]
    exact mul_ne_zero hL_det hL_det
  exact det_ne_zero_of_scaled_reg0 M U Uᵀ A hscaled hA_det0

/-- **Helper (`affColIndep_of_gInd_eq_one`):**
If `A, B ⊆ V` are disjoint `(s + 1)`-subsets with `g(A, B) = blockDet L A B + blockDet Lᵀ A B = 1`,
and `r ∈ B`, `eD : Fin s ≃ B.erase r`, then `E_{i, q} = L_{q, eD i} + L_{q, r}` satisfies `AffColIndep` on `A`! -/
lemma affColIndep_of_gInd_eq_one {V : Type} [Fintype V] [DecidableEq V]
    (L : Tournament V) {s : ℕ} (A B : Finset V) (hdisj : Disjoint A B)
    (hA : A.card = s + 1) (hB : B.card = s + 1)
    (hg : blockDet (Matrix.of L.adj) A B + blockDet (Matrix.of (fun u v => L.adj v u)) A B = 1)
    (r : V) (hr : r ∈ B) (eD : Fin s ≃ {v : V // v ∈ B.erase r}) :
    AffColIndep (fun (i : Fin s) (q : {v : V // v ∈ A}) => L.adj q.1 (eD i).1 + L.adj q.1 r) := by
  let eA : Fin (s + 1) ≃ {v : V // v ∈ A} := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let eB : Fin (s + 1) ≃ {v : V // v ∈ B} :=
    { toFun := Fin.cons ⟨r, hr⟩ (fun i => ⟨(eD i).1, (Finset.mem_erase.mp (eD i).2).2⟩)
      invFun := fun q =>
        if hqr : q.1 = r then 0
        else (eD.symm ⟨q.1, Finset.mem_erase.mpr ⟨hqr, q.2⟩⟩).succ
      left_inv := fun i => by
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp
        · have hne : (eD i').1 ≠ r := (Finset.mem_erase.mp (eD i').2).1
          simp [hne]
      right_inv := fun q => by
        by_cases hqr : q.1 = r
        · simp [hqr]; exact Subtype.ext hqr.symm
        · simp [hqr] }
  let M : Matrix (Fin (s + 1)) (Fin (s + 1)) (ZMod 2) :=
    Matrix.of fun i j => L.adj (eA i).1 (eB j).1
  have hblk1 : blockDet (Matrix.of L.adj) A B = M.det := by
    rw [blockDet_eq_det _ A B eA eB]; rfl
  have hblk2 : blockDet (Matrix.of (fun u v => L.adj v u)) A B =
      (M + Matrix.of (fun _ _ => (1 : ZMod 2))).det := by
    rw [blockDet_eq_det _ A B eA eB]
    congr 1; ext i j
    have hne : (eA i).1 ≠ (eB j).1 := fun h => Finset.disjoint_left.mp hdisj (eA i).2 (h ▸ (eB j).2)
    have hc := L.complete (eA i).1 (eB j).1 hne
    have h2 : ∀ x y : ZMod 2, x + y = 1 → y = x + 1 := by decide
    simpa [M, Matrix.submatrix_apply] using h2 _ _ hc
  have haff_det : (affColMat M).det = 1 := by
    rw [← det_add_ones_eq_affCol (by omega : 1 ≤ s + 1) M, ← hblk1, ← hblk2, hg]
  -- Now prove `AffColIndep`: `∑ i, c i * (L q (eD i) + L q r) + α = 0` ⇒ `affColMat M *ᵥ Fin.cons α c = 0`!
  intro c α hrel
  let u : Fin (s + 1) → ZMod 2 := Fin.cons α c
  have hMu : (affColMat M) *ᵥ u = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Fin.sum_univ_succ]
    have h0 : affColMat M i 0 * u 0 = α := by simp [affColMat, u]
    have hrest : (∑ j : Fin s, affColMat M i j.succ * u j.succ) =
        ∑ j : Fin s, c j * (L.adj (eA i).1 (eD j).1 + L.adj (eA i).1 r) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne0 : j.succ.1 ≠ 0 := by simp
      have h0eq : (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.succ.2⟩ : Fin (s + 1)) = 0 := rfl
      simp only [affColMat, Matrix.of_apply, if_neg hne0, h0eq, u, Fin.cons_succ, M, eB, Equiv.coe_fn_mk,
        Fin.cons_zero]
      ring
    rw [h0, hrest, add_comm]
    exact hrel (eA i)
  have hu0 : u = 0 := by
    have hunit : IsUnit (affColMat M).det := by rw [haff_det]; exact isUnit_one
    have := congrArg ((affColMat M)⁻¹ *ᵥ ·) hMu
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  exact ⟨fun i => by simpa [u] using congrFun hu0 i.succ, by simpa [u] using congrFun hu0 0⟩

/-- **Theorem 1.13 (Conjecture D for the ENTIRE Infinite Family `N = 4s + 5, (4s, 2)`, ALL `s ≥ 1`, 100% Pure Math!):**
For EVERY integer `s ≥ 1` (`N = 9, 13, 17, 21, ...`) and EVERY tournament `L` on `N = 4s + 5` vertices,
the bilinear form `B_{4s + 5, L}` on `P_{4s, 2}` is **non-degenerate** over BOTH `𝔽₂(w₁, ..., w_N)` AND `ℚ(w₁, ..., w_N)`! -/
theorem conjd_4s_plus_5 {s : ℕ} (hs : 1 ≤ s) (L : Tournament (Fin (4 * s + 5))) :
    (biformMat L (genNodes (4 * s + 5) (ZMod 2)) (4 * s) 2).det ≠ 0 ∧
    (biformMat L (genNodes (4 * s + 5) ℚ) (4 * s) 2).det ≠ 0 := by
  classical
  -- Step 1: Delete vertex `v₀ = ⟨4 * s + 4, _⟩` and apply Theorem 1.12 (`g4_cycle_parity_thm`) on `4 * (s + 1)` vertices!
  let emb : Fin (4 * (s + 1)) ↪ Fin (4 * s + 5) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let L' : Tournament (Fin (4 * (s + 1))) :=
    { adj := fun u v => L.adj (emb u) (emb v)
      irrefl := fun u => L.irrefl (emb u)
      complete := fun u v h => L.complete (emb u) (emb v) (fun h' => h (emb.injective h')) }
  rcases (g4_cycle_parity_thm (by omega : 1 ≤ s + 1) L').2 with ⟨col, hcol_mem⟩
  simp only [g4Cycles, Finset.mem_filter] at hcol_mem
  have hord : col ∈ ord4Part (s + 1) := (Finset.mem_filter.mp hcol_mem.1).1
  have hg4 : g4Weight L' col = 1 := hcol_mem.2
  have hcol_card : ∀ c : ZMod 4, (colorClass col c).card = s + 1 := (mem_ord4Part.mp hord)
  -- Helper: each cyclic edge `c → c + 1` has `g = 1`!
  have hg_edge : ∀ c : ZMod 4,
      blockDet (Matrix.of L'.adj) (colorClass col c) (colorClass col (c + 1)) +
      blockDet (Matrix.of (fun u v => L'.adj v u)) (colorClass col c) (colorClass col (c + 1)) = 1 := by
    intro c
    have hne : blockDet (Matrix.of L'.adj) (colorClass col c) (colorClass col (c + 1)) +
        blockDet (Matrix.of (fun u v => L'.adj v u)) (colorClass col c) (colorClass col (c + 1)) ≠ 0 := by
      intro h0
      have hprod0 : g4Weight L' col = 0 := Finset.prod_eq_zero (Finset.mem_univ c) h0
      rw [hg4] at hprod0; exact one_ne_zero hprod0
    generalize blockDet (Matrix.of L'.adj) (colorClass col c) (colorClass col (c + 1)) +
        blockDet (Matrix.of (fun u v => L'.adj v u)) (colorClass col c) (colorClass col (c + 1)) = z at hne ⊢
    revert z hne; decide
  -- Lift the 4 color classes `B_c := (colorClass col c).image emb` into `Fin (4 * s + 5)`!
  let B : ZMod 4 → Finset (Fin (4 * s + 5)) := fun c => (colorClass col c).image emb
  have hB_card : ∀ c : ZMod 4, (B c).card = s + 1 := fun c => by
    rw [Finset.card_image_of_injective _ emb.injective, hcol_card c]
  have hB_disj : ∀ c₁ c₂ : ZMod 4, c₁ ≠ c₂ → Disjoint (B c₁) (B c₂) := fun c₁ c₂ hne => by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u₂, hu₂, heq⟩
    have hu : u₁ = u₂ := emb.injective heq.symm
    subst hu
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hB_g : ∀ c : ZMod 4,
      blockDet (Matrix.of L.adj) (B c) (B (c + 1)) +
      blockDet (Matrix.of (fun u v => L.adj v u)) (B c) (B (c + 1)) = 1 := fun c => by
    let e1 : Fin (s + 1) ≃ colorClass col c := (Fintype.equivFinOfCardEq (by simp [hcol_card c])).symm
    let e2 : Fin (s + 1) ≃ colorClass col (c + 1) := (Fintype.equivFinOfCardEq (by simp [hcol_card (c + 1)])).symm
    let e1' : Fin (s + 1) ≃ B c :=
      { toFun := fun i => ⟨emb (e1 i).1, Finset.mem_image_of_mem emb (e1 i).2⟩
        invFun := fun v => e1.symm ⟨Classical.choose (Finset.mem_image.mp v.2), (Classical.choose_spec (Finset.mem_image.mp v.2)).1⟩
        left_inv := fun i => by
          dsimp only
          have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem emb (e1 i).2))
          have : (⟨Classical.choose _, hspec.1⟩ : colorClass col c) = e1 i := Subtype.ext (emb.injective hspec.2)
          rw [this, Equiv.symm_apply_apply]
        right_inv := fun v => by
          dsimp only; apply Subtype.ext
          rw [Equiv.apply_symm_apply]; exact (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
    let e2' : Fin (s + 1) ≃ B (c + 1) :=
      { toFun := fun i => ⟨emb (e2 i).1, Finset.mem_image_of_mem emb (e2 i).2⟩
        invFun := fun v => e2.symm ⟨Classical.choose (Finset.mem_image.mp v.2), (Classical.choose_spec (Finset.mem_image.mp v.2)).1⟩
        left_inv := fun i => by
          dsimp only
          have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem emb (e2 i).2))
          have : (⟨Classical.choose _, hspec.1⟩ : colorClass col (c + 1)) = e2 i := Subtype.ext (emb.injective hspec.2)
          rw [this, Equiv.symm_apply_apply]
        right_inv := fun v => by
          dsimp only; apply Subtype.ext
          rw [Equiv.apply_symm_apply]; exact (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
    rw [blockDet_eq_det _ (B c) (B (c + 1)) e1' e2', blockDet_eq_det _ (B c) (B (c + 1)) e1' e2']
    have h := hg_edge c
    rw [blockDet_eq_det (Matrix.of L'.adj) (colorClass col c) (colorClass col (c + 1)) e1 e2,
      blockDet_eq_det (Matrix.of (fun u v => L'.adj v u)) (colorClass col c) (colorClass col (c + 1)) e1 e2] at h
    exact h
  -- Step 2: Pick `r₁ ∈ B 1`, `D₁ := (B 1).erase r₁`, `r₂ ∈ B 3`, `D₂ := (B 3).erase r₂`!
  have hB1_ne : (B 1).Nonempty := Finset.card_pos.mp (by rw [hB_card 1]; omega)
  have hB3_ne : (B 3).Nonempty := Finset.card_pos.mp (by rw [hB_card 3]; omega)
  rcases hB1_ne with ⟨r₁, hr₁⟩
  rcases hB3_ne with ⟨r₂, hr₂⟩
  have hr₁₂ : r₁ ≠ r₂ := fun h => Finset.disjoint_left.mp (hB_disj 1 3 (by decide)) hr₁ (h ▸ hr₂)
  have hD1_card : ((B 1).erase r₁).card = s := by rw [Finset.card_erase_of_mem hr₁, hB_card 1]; omega
  have hD2_card : ((B 3).erase r₂).card = s := by rw [Finset.card_erase_of_mem hr₂, hB_card 3]; omega
  let eD₁ : Fin s ≃ {v // v ∈ (B 1).erase r₁} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hD1_card)).symm
  let eD₂ : Fin s ≃ {v // v ∈ (B 3).erase r₂} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hD2_card)).symm
  let a : Fin (s + s) → Fin (4 * s + 5) := Fin.addCases (fun i => (eD₁ i).1) (fun i => (eD₂ i).1)
  let tgt : Fin (s + s) → Fin (4 * s + 5) := Fin.addCases (fun _ => r₁) (fun _ => r₂)
  have ha_inj : Function.Injective a := by
    intro i j hij
    induction i using Fin.addCases with
    | left i₁ =>
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [a, Fin.addCases_left] at hij
        exact congrArg (Fin.castAdd s) (eD₁.injective (Subtype.ext hij))
      | right j₂ =>
        simp only [a, Fin.addCases_left, Fin.addCases_right] at hij
        exfalso
        exact Finset.disjoint_left.mp (hB_disj 1 3 (by decide))
          (Finset.mem_erase.mp (eD₁ i₁).2).2 (hij ▸ (Finset.mem_erase.mp (eD₂ j₂).2).2)
    | right i₂ =>
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [a, Fin.addCases_left, Fin.addCases_right] at hij
        exfalso
        exact Finset.disjoint_left.mp (hB_disj 1 3 (by decide))
          (Finset.mem_erase.mp (eD₁ j₁).2).2 (hij.symm ▸ (Finset.mem_erase.mp (eD₂ i₂).2).2)
      | right j₂ =>
        simp only [a, Fin.addCases_right] at hij
        exact congrArg (Fin.natAdd s) (eD₂.injective (Subtype.ext hij))
  have hdisj_atgt : ∀ i j : Fin (s + s), a i ≠ tgt j := by
    intro i j h
    induction i using Fin.addCases with
    | left i₁ =>
      induction j using Fin.addCases with
      | left _ =>
        simp only [a, tgt, Fin.addCases_left] at h
        exact (Finset.mem_erase.mp (eD₁ i₁).2).1 h
      | right _ =>
        simp only [a, tgt, Fin.addCases_left, Fin.addCases_right] at h
        exact Finset.disjoint_left.mp (hB_disj 1 3 (by decide)) (Finset.mem_erase.mp (eD₁ i₁).2).2 (h ▸ hr₂)
    | right i₂ =>
      induction j using Fin.addCases with
      | left _ =>
        simp only [a, tgt, Fin.addCases_left, Fin.addCases_right] at h
        exact Finset.disjoint_left.mp (hB_disj 1 3 (by decide)) hr₁ (h ▸ (Finset.mem_erase.mp (eD₂ i₂).2).2)
      | right _ =>
        simp only [a, tgt, Fin.addCases_right] at h
        exact (Finset.mem_erase.mp (eD₂ i₂).2).1 h
  -- Step 3: Build `V_rem := {v // ∀ i, v ≠ a i}`, `R := {v : V_rem // v ≠ r₁' ∧ v ≠ r₂'}`, and disjoint bases `B₀_R, B₂_R ⊆ R`!
  have hr1_tgt : tgt (Fin.castAdd s ⟨0, hs⟩) = r₁ := Fin.addCases_left ⟨0, hs⟩
  have hr2_tgt : tgt (Fin.natAdd s ⟨0, hs⟩) = r₂ := Fin.addCases_right ⟨0, hs⟩
  let V_rem := {v : Fin (4 * s + 5) // ∀ i : Fin (s + s), v ≠ a i}
  let r₁' : V_rem := ⟨r₁, fun i => hr1_tgt ▸ (hdisj_atgt i (Fin.castAdd s ⟨0, hs⟩)).symm⟩
  let r₂' : V_rem := ⟨r₂, fun i => hr2_tgt ▸ (hdisj_atgt i (Fin.natAdd s ⟨0, hs⟩)).symm⟩
  have hr₁₂' : r₁' ≠ r₂' := fun h => hr₁₂ (congrArg Subtype.val h)
  let R := {v : V_rem // v ≠ r₁' ∧ v ≠ r₂'}
  have hcardR : Fintype.card R = 2 * s + 3 := by
    let S_del : Finset (Fin (4 * s + 5)) := insert r₁ (insert r₂ (Finset.univ.image a))
    have hr2_not : r₂ ∉ Finset.univ.image a := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i; exact hr2_tgt ▸ hdisj_atgt i (Fin.natAdd s ⟨0, hs⟩)
    have hr1_not : r₁ ∉ insert r₂ (Finset.univ.image a) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨hr₁₂, fun i => hr1_tgt ▸ hdisj_atgt i (Fin.castAdd s ⟨0, hs⟩)⟩
    have hS_card : S_del.card = 2 * s + 2 := by
      rw [Finset.card_insert_of_notMem hr1_not, Finset.card_insert_of_notMem hr2_not,
        Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
      omega
    have heq : Fintype.card R = (Finset.univ \ S_del).card := by
      let e : R ≃ {v : Fin (4 * s + 5) // v ∈ Finset.univ \ S_del} :=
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
  -- Lift `B 0` and `B 2` as disjoint `(s + 1)`-element `Finset R`s!
  have hB02_mem : ∀ (c : ZMod 4), (c = 0 ∨ c = 2) → ∀ v ∈ B c,
      (∀ i : Fin (s + s), v ≠ a i) ∧ v ≠ r₁ ∧ v ≠ r₂ := by
    intro c hc v hv
    have hd1 : c ≠ 1 := by rcases hc with rfl | rfl <;> decide
    have hd3 : c ≠ 3 := by rcases hc with rfl | rfl <;> decide
    refine ⟨fun i => ?_, fun h => Finset.disjoint_left.mp (hB_disj c 1 hd1) hv (h ▸ hr₁),
      fun h => Finset.disjoint_left.mp (hB_disj c 3 hd3) hv (h ▸ hr₂)⟩
    induction i using Fin.addCases with
    | left i₁ =>
      simp only [a, Fin.addCases_left]
      exact fun h => Finset.disjoint_left.mp (hB_disj c 1 hd1) hv (h ▸ (Finset.mem_erase.mp (eD₁ i₁).2).2)
    | right i₂ =>
      simp only [a, Fin.addCases_right]
      exact fun h => Finset.disjoint_left.mp (hB_disj c 3 hd3) hv (h ▸ (Finset.mem_erase.mp (eD₂ i₂).2).2)
  let B0_R : Finset R := Finset.univ.filter (fun q : R => q.1.1 ∈ B 0)
  let B2_R : Finset R := Finset.univ.filter (fun q : R => q.1.1 ∈ B 2)
  let Bpair : Fin 2 → Finset R := fun k => if k = 0 then B0_R else B2_R
  have hBpair_disj : Pairwise (fun k l : Fin 2 => Disjoint (Bpair k) (Bpair l)) := by
    intro k l hne
    fin_cases k <;> fin_cases l
    · exact absurd rfl hne
    · rw [Finset.disjoint_left]; intro q h0 h2
      exact Finset.disjoint_left.mp (hB_disj 0 2 (by decide))
        (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h2).2
    · rw [Finset.disjoint_left]; intro q h2 h0
      exact Finset.disjoint_left.mp (hB_disj 2 0 (by decide))
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h0).2
    · exact absurd rfl hne
  have hB0_card : B0_R.card = s + 1 := by
    rw [← hB_card 0]
    refine Finset.card_bij (fun q _ => q.1.1) (fun _ hq => (Finset.mem_filter.mp hq).2)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) (fun v hv => ?_)
    have hmem := hB02_mem 0 (Or.inl rfl) v hv
    exact ⟨⟨⟨v, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hB2_card : B2_R.card = s + 1 := by
    rw [← hB_card 2]
    refine Finset.card_bij (fun q _ => q.1.1) (fun _ hq => (Finset.mem_filter.mp hq).2)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) (fun v hv => ?_)
    have hmem := hB02_mem 2 (Or.inr rfl) v hv
    exact ⟨⟨⟨v, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hBpair_card : ∀ k : Fin 2, (Bpair k).card = s + 1 := fun k => by
    fin_cases k
    · exact hB0_card
    · exact hB2_card
  -- Step 4: Verify `AffColIndep` on `B0_R` and `B2_R` for BOTH `E₁` and `E₂` via `affColIndep_of_gInd_eq_one`!
  let ind_rem : Fin (s + s) → V_rem → ZMod 2 :=
    fun i q => if q.1 = tgt i then 0 else L.adj q.1 (a i) + L.adj q.1 (tgt i)
  let E₁ : Fin s → R → ZMod 2 := fun c q => ind_rem (Fin.castAdd s c) q.1
  let E₂ : Fin s → R → ZMod 2 := fun c q => ind_rem (Fin.natAdd s c) q.1
  have hE₁_eq : ∀ (c : Fin s) (q : R), E₁ c q = L.adj q.1.1 (eD₁ c).1 + L.adj q.1.1 r₁ := fun c q => by
    have hqr : q.1.1 ≠ r₁ := fun h => q.2.1 (Subtype.ext h)
    simp only [E₁, ind_rem, tgt, a, Fin.addCases_left, if_neg hqr]
  have hE₂_eq : ∀ (c : Fin s) (q : R), E₂ c q = L.adj q.1.1 (eD₂ c).1 + L.adj q.1.1 r₂ := fun c q => by
    have hqr : q.1.1 ≠ r₂ := fun h => q.2.2 (Subtype.ext h)
    simp only [E₂, ind_rem, tgt, a, Fin.addCases_right, if_neg hqr]
  have hblockDet_symm : ∀ (c₁ c₂ : ZMod 4),
      blockDet (Matrix.of L.adj) (B c₁) (B c₂) + blockDet (Matrix.of (fun u v => L.adj v u)) (B c₁) (B c₂) =
      blockDet (Matrix.of L.adj) (B c₂) (B c₁) + blockDet (Matrix.of (fun u v => L.adj v u)) (B c₂) (B c₁) := fun c₁ c₂ => by
    let e1 : Fin (s + 1) ≃ B c₁ := (Fintype.equivFinOfCardEq (by simp [hB_card c₁])).symm
    let e2 : Fin (s + 1) ≃ B c₂ := (Fintype.equivFinOfCardEq (by simp [hB_card c₂])).symm
    rw [blockDet_eq_det _ (B c₁) (B c₂) e1 e2, blockDet_eq_det _ (B c₁) (B c₂) e1 e2,
      blockDet_eq_det _ (B c₂) (B c₁) e2 e1, blockDet_eq_det _ (B c₂) (B c₁) e2 e1]
    have h1 : (Matrix.of L.adj).submatrix (fun i => (e1 i).1) (fun j => (e2 j).1) =
        ((Matrix.of (fun u v => L.adj v u)).submatrix (fun i => (e2 i).1) (fun j => (e1 j).1))ᵀ := rfl
    have h2 : (Matrix.of (fun u v => L.adj v u)).submatrix (fun i => (e1 i).1) (fun j => (e2 j).1) =
        ((Matrix.of L.adj).submatrix (fun i => (e2 i).1) (fun j => (e1 j).1))ᵀ := rfl
    rw [h1, h2, Matrix.det_transpose, Matrix.det_transpose, add_comm]
  have hbasis₁ : ∀ k : Fin 2, AffColIndep (fun c (q : {v : R // v ∈ Bpair k}) => E₁ c q.1) := fun k => by
    fin_cases k
    · have h01 : blockDet (Matrix.of L.adj) (B 0) (B 1) +
          blockDet (Matrix.of (fun u v => L.adj v u)) (B 0) (B 1) = 1 := hB_g 0
      have hind := affColIndep_of_gInd_eq_one L (B 0) (B 1) (hB_disj 0 1 (by decide))
        (hB_card 0) (hB_card 1) h01 r₁ hr₁ eD₁
      intro c α hrel
      refine hind c α (fun v => ?_)
      have hmem := hB02_mem 0 (Or.inl rfl) v.1 v.2
      let q : R := ⟨⟨v.1, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩
      have hqB : q ∈ Bpair 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
      simpa only [hE₁_eq] using hrel ⟨q, hqB⟩
    · have h21 : blockDet (Matrix.of L.adj) (B 2) (B 1) +
          blockDet (Matrix.of (fun u v => L.adj v u)) (B 2) (B 1) = 1 := by
        rw [hblockDet_symm 2 1]; exact hB_g 1
      have hind := affColIndep_of_gInd_eq_one L (B 2) (B 1) (hB_disj 2 1 (by decide))
        (hB_card 2) (hB_card 1) h21 r₁ hr₁ eD₁
      intro c α hrel
      refine hind c α (fun v => ?_)
      have hmem := hB02_mem 2 (Or.inr rfl) v.1 v.2
      let q : R := ⟨⟨v.1, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩
      have hqB : q ∈ Bpair 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
      simpa only [hE₁_eq] using hrel ⟨q, hqB⟩
  have hbasis₂ : ∀ k : Fin 2, AffColIndep (fun c (q : {v : R // v ∈ Bpair k}) => E₂ c q.1) := fun k => by
    fin_cases k
    · have h03 : blockDet (Matrix.of L.adj) (B 0) (B 3) +
          blockDet (Matrix.of (fun u v => L.adj v u)) (B 0) (B 3) = 1 := by
        rw [hblockDet_symm 0 3]; exact hB_g 3
      have hind := affColIndep_of_gInd_eq_one L (B 0) (B 3) (hB_disj 0 3 (by decide))
        (hB_card 0) (hB_card 3) h03 r₂ hr₂ eD₂
      intro c α hrel
      refine hind c α (fun v => ?_)
      have hmem := hB02_mem 0 (Or.inl rfl) v.1 v.2
      let q : R := ⟨⟨v.1, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩
      have hqB : q ∈ Bpair 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
      simpa only [hE₂_eq] using hrel ⟨q, hqB⟩
    · have h23 : blockDet (Matrix.of L.adj) (B 2) (B 3) +
          blockDet (Matrix.of (fun u v => L.adj v u)) (B 2) (B 3) = 1 := hB_g 2
      have hind := affColIndep_of_gInd_eq_one L (B 2) (B 3) (hB_disj 2 3 (by decide))
        (hB_card 2) (hB_card 3) h23 r₂ hr₂ eD₂
      intro c α hrel
      refine hind c α (fun v => ?_)
      have hmem := hB02_mem 2 (Or.inr rfl) v.1 v.2
      let q : R := ⟨⟨v.1, hmem.1⟩, fun h => hmem.2.1 (congrArg Subtype.val h), fun h => hmem.2.2 (congrArg Subtype.val h)⟩
      have hqB : q ∈ Bpair 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
      simpa only [hE₂_eq] using hrel ⟨q, hqB⟩
  -- Step 5: Apply Theorem 1.6 (`det_HmatSq_ne_zero_of_disjoint_bases`) to BOTH `E₁` and `E₂`,
  -- then embed BOTH into ONE shared field `GenField (2 * s + 5) (ZMod 2)` via `HmatSq_embed_genField`!
  have hwit₁ := det_HmatSq_ne_zero_of_disjoint_bases hs (by omega : 1 ≤ 2) E₁ Bpair hBpair_disj hBpair_card hbasis₁
  have hwit₂ := det_HmatSq_ne_zero_of_disjoint_bases hs (by omega : 1 ≤ 2) E₂ Bpair hBpair_disj hBpair_card hbasis₂
  let eR : R ≃ Fin (2 * s + 3) := (Fintype.equivFin R).trans (finCongr hcardR)
  let ιR : R ↪ Fin (2 * s + 5) :=
    ⟨fun q => ⟨(eR q).1, by omega⟩, fun q₁ q₂ h => eR.injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  let Ntot := 2 * s + 5
  let w0G : R → GenField Ntot (ZMod 2) := fun q => genNodes Ntot (ZMod 2) (ιR q)
  have hw0G : Function.Injective w0G := (genNodes_injective Ntot (ZMod 2)).comp ιR.injective
  let α₁ : GenField Ntot (ZMod 2) := genNodes Ntot (ZMod 2) ⟨2 * s + 3, by omega⟩
  let α₂ : GenField Ntot (ZMod 2) := genNodes Ntot (ZMod 2) ⟨2 * s + 4, by omega⟩
  have hα_ne0 : ∀ idx : Fin Ntot, genNodes Ntot (ZMod 2) idx ≠ 0 := fun idx h0 => by
    have hX0 : (MvPolynomial.X idx : MvPolynomial (Fin Ntot) (ZMod 2)) = 0 :=
      IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
    have hc := congrArg (MvPolynomial.eval (fun _ : Fin Ntot => (1 : ZMod 2))) hX0
    simp at hc
  have hα₁_ne : α₁ ≠ 0 := hα_ne0 ⟨2 * s + 3, by omega⟩
  have hα₂_ne : α₂ ≠ 0 := hα_ne0 ⟨2 * s + 4, by omega⟩
  have hα₁₂_ne : α₁ ≠ α₂ := fun h => by
    have := genNodes_injective Ntot (ZMod 2) h
    have hv := congrArg Fin.val this; simp at hv
  have hH₁G : (HmatSq w0G 2 E₁).det ≠ 0 := HmatSq_embed_genField 2 E₁ hwit₁ ιR
  have hH₂G : (HmatSq w0G 2 E₂).det ≠ 0 := HmatSq_embed_genField 2 E₂ hwit₂ ιR
  -- Step 6: Apply `two_target_split_box_limit`, then `genBordered_multi_coalesce` (`2s` coalescings),
  -- then `genBorderedMat_k0_det_eq_b3Mat`, `b3_gen_and_rat_of_char2_witness`, and `biform_nondeg_of_b3_det_ne_zero`!
  let delta_rem : Fin (s + s) → Fin (s + s) → ZMod 2 :=
    fun i₁ i₂ => if tgt i₁ = tgt i₂ then 0 else
      L.adj (a i₁) (a i₂) + L.adj (a i₁) (tgt i₂) + L.adj (tgt i₁) (a i₂) + L.adj (tgt i₁) (tgt i₂)
  have hsplit := @two_target_split_box_limit V_rem (GenField Ntot (ZMod 2)) _ _ inferInstance
    (charP_genField_zmod2 Ntot) (inducedTournament L (fun v => ∀ i : Fin (s + s), v ≠ a i))
    s hs r₁' r₂' hr₁₂' hcardR ind_rem
    (fun c => by simp only [ind_rem, tgt, r₁', Fin.addCases_left, ↓reduceIte])
    (fun c => by simp only [ind_rem, tgt, r₂', Fin.addCases_right, ↓reduceIte])
    delta_rem w0G hw0G α₁ α₂ hα₁_ne hα₂_ne hα₁₂_ne hH₁G hH₂G
  rcases hsplit with ⟨w1, hw1, hdet1⟩
  have hanc_eq : (Fin.addCases (fun _ => r₁') (fun _ => r₂') : Fin (s + s) → V_rem) =
      fun i => ⟨tgt i, fun j => (hdisj_atgt j i).symm⟩ := by
    funext i
    induction i using Fin.addCases with
    | left c => apply Subtype.ext; simp only [tgt, r₁', Fin.addCases_left]
    | right c => apply Subtype.ext; simp only [tgt, r₂', Fin.addCases_right]
  rw [hanc_eq] at hdet1
  have : CharP (GenField Ntot (ZMod 2)) 2 := charP_genField_zmod2 Ntot
  have hmulti := genBordered_multi_coalesce L (2 * s - 1) 2 (s + s) a tgt ha_inj hdisj_atgt
    ⟨RatFunc (GenField Ntot (ZMod 2)), inferInstance, inferInstance, w1, hw1, hdet1⟩
  rcases hmulti with ⟨K2, _, _, w2, hw2, hdet2⟩
  have hd_eq : (2 * s - 1) + (s + s) = 4 * s - 1 := by omega
  rw [hd_eq, genBorderedMat_k0_det_eq_b3Mat] at hdet2
  have hb3 := (b3_gen_and_rat_of_char2_witness L ⟨K2, inferInstance, inferInstance, w2, hw2, hdet2⟩).1
  exact biform_nondeg_of_b3_det_ne_zero (by omega) (by omega) (by omega) L hb3

end Theorem113

end Harborth.Paper2
