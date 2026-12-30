import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Harborth.Tools.Detectors
import Harborth.Tools.Tournaments

/-!
# Algebraic tools: Balanced
Paper: Section `sec:tools`.
Parts: Reversal, Detector, DetectorDeriv, DetectorRows, DetectorGeneric, BalancedBox, BalancedForm,
BalancedRadical, BalancedDescent, BalancedDetector. Last result: `balanced_detector`.
-/

/-! ### Reversal -/
section
open scoped BigOperators Matrix
open Polynomial

namespace Harborth.Tournaments

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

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

end SmallBaseCases

end Harborth.Tournaments
end

/-! ### Detector -/
section
open scoped BigOperators Matrix
namespace Harborth.Tournaments
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The two generic fields in the public statement. -/
def DetectorHolds {N : ℕ} (L : Tournament (Fin N)) (a b : ℕ) : Prop :=
    (biformMat L (genNodes N (ZMod 2)) a b).det ≠ 0 ∧
    (biformMat L (genNodes N ℚ) a b).det ≠ 0

end Harborth.Tournaments
end

/-! ### DetectorDeriv -/
section
namespace Harborth.Tournaments
open Polynomial Harborth.Detectors
variable {K : Type} [Field K] [CharP K 2] {n a : ℕ} {w : Fin n → K}

omit [CharP K 2] in
private lemma moments (hw : Function.Injective w) {j : ℕ} (hj : j < n) :
    (∑ i, lagWt w i * w i ^ j) = if j+1 = n then 1 else 0 := by
  split
  · have eq := coeff_top_eq_sum_lagrange hw (by omega) (P := X ^ j)
      (by rw [natDegree_X_pow]; omega)
    simpa [coeff_X_pow,show n-1 = j by omega,lagWt_eq_lagrangeWeight] using eq.symm
  · exact lagWt_sum_pow_zero hw (by rw [Fintype.card_fin]; omega)

private lemma double_moment (hw : Function.Injective w) (ha : a ≤ n) {j : ℕ} (hj : j < n) :
    (∑ i, (↑(a+j) : K) * lagWt w i ^ 2 * w i ^ (a+j-1)) =
      (if a = n then 1 else 0 : K) * (∑ i, lagWt w i * w i ^ j) := by
  rw [moments hw hj]
  rcases Nat.even_or_odd (a+j) with ⟨k,hk⟩|⟨k,hk⟩
  · have : (↑(a+j) : K) = 0 := by rw [hk,Nat.cast_add,char2_add_self]
    rw [this]
    split_ifs <;> first | omega | simp
  · have : (↑(a+j) : K) = 1 := by
      rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,show (2:K) = 0 from by
        simpa using CharP.cast_eq_zero K 2,zero_mul,zero_add]
    rw [this, show a+j-1 = k*2 by omega]
    simp only [one_mul,pow_mul,← mul_pow,← CharTwo.sum_sq]
    rw [moments hw (by omega : k < n)]
    split_ifs <;> first | omega | simp

theorem weight_derivative (hw : Function.Injective w) (ha : a ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagWt w i * w i ^ a) (i : Fin n) :
    D (lagWt w i) = (a:K) * lagWt w i ^ 2 * w i ^ (a-1) +
      (if a = n then 1 else 0 : K) * lagWt w i := by
  let err := fun p => D (lagWt w p) - ((a:K) * lagWt w p ^ 2 * w p ^ (a-1) +
      (if a = n then 1 else 0 : K) * lagWt w p)
  suffices err = 0 from sub_eq_zero.mp (congrFun this i)
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hw
  intro j
  have diff : ∑ p, D (lagWt w p * w p ^ j.val) = 0 := by
    rw [← map_sum, moments hw j.isLt]
    split <;> simp
  have dm := double_moment hw ha j.isLt
  have term (p : Fin n) :
      err p * w p ^ j.val =
        D (lagWt w p * w p ^ j.val) +
        ↑(a+j.val) * lagWt w p ^ 2 * w p ^ (a+j.val-1) -
        (if a = n then 1 else 0 : K) * (lagWt w p * w p ^ j.val) := by
    simp only [err,D.leibniz,D.leibniz_pow,act,smul_eq_mul,nsmul_eq_mul,Nat.cast_add]
    by_cases za : a = 0
    · rw [za,Nat.cast_zero,pow_zero,zero_add,zero_add]
      ring_nf
      simp only [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2, mul_zero,add_zero]
    by_cases zj : j.val = 0
    · rw [zj,Nat.cast_zero,pow_zero,add_zero,add_zero]
      simp only [char2_sub_eq_add]
      ring
    rw [show a+j.val-1 = a-1+j.val by omega,pow_add]
    have ex : w p ^ (a-1) * w p ^ j.val = w p ^ a * w p ^ (j.val-1) := by
      rw [←pow_add,←pow_add,show a-1+j.val=a+(j.val-1) by omega]
    rw [ex]
    simp only [char2_sub_eq_add]
    ring_nf
    simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]
    rw [mul_assoc _ (w p ^ (a-1)),ex]; ring
  simp_rw [term,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [diff,zero_add,dm,Finset.mul_sum,sub_self]

private lemma sq_zero (D : Derivation ℤ K K) (x : K) : D (x^2) = 0 := by
  rw [sq,D.leibniz,char2_add_self]

private lemma first_diff (hw : Function.Injective w) (ha : 2*a ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagWt w i * w i ^ (2*a))
    (i j : Fin n) (x : K) :
    D (lagWt w i * lagWt w j * w i * x^2) =
    lagWt w j * (lagWt w i * w i^a * x)^2 := by
  have dz (p : Fin n) : D (lagWt w p) = (if 2*a=n then 1 else 0 : K) * lagWt w p := by
    rw [weight_derivative hw ha D act,Nat.cast_mul, CharP.cast_eq_zero K 2,zero_mul,zero_mul,zero_mul,zero_add]
  have pair : D (lagWt w i * lagWt w j) = 0 := by
    rw [D.leibniz,dz,dz,smul_eq_mul,smul_eq_mul]
    rw [show lagWt w i * ((if 2*a=n then 1 else 0 : K) * lagWt w j) =
      lagWt w j * ((if 2*a=n then 1 else 0 : K) * lagWt w i) by ring,char2_add_self]
  rw [D.leibniz,sq_zero,D.leibniz,pair,act,mul_comm 2 a,pow_mul]
  simp only [smul_eq_mul]
  ring

private lemma second_diff {b : ℕ} (hw : Function.Injective w) (hb : 2*b+1 ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagWt w i * w i ^ (2*b+1))
    (j : Fin n) (x : K) :
    D (lagWt w j * x^2) + (if 2*b+1=n then 1 else 0 : K) * (lagWt w j * x^2) =
    (lagWt w j * w j^b * x)^2 := by
  rw [D.leibniz,sq_zero,weight_derivative hw hb D act,Nat.cast_add,Nat.cast_mul,
    CharP.cast_eq_zero K 2,Nat.cast_one,zero_mul,zero_add,Nat.add_sub_cancel,
    mul_comm 2 b, pow_mul]
  simp only [smul_eq_mul]
  ring_nf
  simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]

/-- Ordered sum. S need not be a polynomial; it can be any table of evaluated
    values. The factor L is binary and hence idempotent. -/
noncomputable def phiTable (L : Tournament (Fin n)) (w : Fin n → K) (S : Fin n → Fin n → K) :=
  ∑ i, ∑ j, tourEntry (K := K) (L.adj i j) * lagWt w i * lagWt w j * w i *
    (w i + w j)^2 * S i j ^ 2

/-- The two endpoint identities of the extended derivation theorem in one.
The correction is zero at even n and is the identity when 2b+1=n. -/
theorem extended_test {b : ℕ} (hw : Function.Injective w) (ha : 2*a ≤ n) (hb : 2*b+1 ≤ n)
    (D E : Derivation ℤ K K)
    (even : ∀ i, D (w i) = lagWt w i * w i ^ (2*a))
    (odd : ∀ i, E (w i) = lagWt w i * w i ^ (2*b+1))
    (L : Tournament (Fin n)) (S : Fin n → Fin n → K) :
    E (D (phiTable L w S)) + (if 2*b+1=n then 1 else 0 : K) * D (phiTable L w S) =
    (∑ i, ∑ j, tourEntry (K := K) (L.adj i j) * lagWt w i * lagWt w j *
      (w i + w j) * S i j * (w j ^ b * w i ^ a)) ^ 2 := by
  unfold phiTable
  simp only [map_sum,Finset.mul_sum,← Finset.sum_add_distrib,CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have bit : (tourEntry (K := K) (L.adj i j))^2 = tourEntry (K := K) (L.adj i j) := by
    unfold tourEntry; split <;> simp
  let x := tourEntry (K := K) (L.adj i j) * (w i + w j) * S i j
  have expand : tourEntry (K := K) (L.adj i j) * lagWt w i * lagWt w j * w i *
      (w i + w j)^2 * S i j ^ 2 = lagWt w i * lagWt w j * w i * x^2 := by
    unfold x; rw [mul_pow,mul_pow,bit]; ring
  rw [expand, first_diff hw ha D even, second_diff hw hb E odd]
  unfold x; ring

end Harborth.Tournaments
end

/-! ### DetectorRows -/
section
namespace Harborth.Tournaments
open Harborth.Detectors

variable {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V]
variable {n a b : ℕ}

noncomputable def rowTest (L : Tournament V) (w : V → K) (f g : BivPoly K a b) :=
  ∑ p : V, ∑ q : V, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
    (w p - w q) * evalBiv f (w p) (w q) * evalBiv g (w q) (w p)

theorem rowTest_matrix (L : Tournament (Fin n)) (w : Fin n → K) (f g : BivPoly K a b) :
    rowTest L w f g =
      dotProduct (Function.uncurry f) ((biformMat L w a b).mulVec (Function.uncurry g)) := by
  rw [biformMat_quad]
  simp only [evalBivar,Fintype.sum_prod_type]
  rfl

theorem rowTest_iff (L : Tournament (Fin n)) (w : Fin n → K) :
    (biformMat L w a b).det ≠ 0 ↔
      ∀ f : BivPoly K a b, (∀ g, rowTest L w f g = 0) → f = 0 := by
  constructor
  · intro nd f tests
    have zero : Matrix.vecMul (Function.uncurry f) (biformMat L w a b) = 0 := by
      apply dotProduct_eq_zero
      intro g
      rw [← Matrix.dotProduct_mulVec]
      simpa only [rowTest_matrix,Function.uncurry_curry] using tests (Function.curry g)
    by_contra ne
    apply nd
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    exact ⟨Function.uncurry f,fun h => ne (by funext i j; exact congrFun h (i,j)),zero⟩
  · intro test bad
    obtain ⟨f,ne,hf⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr bad
    have zero := test (Function.curry f) (by
      intro g
      rw [rowTest_matrix,Function.uncurry_curry,Matrix.dotProduct_mulVec,hf,zero_dotProduct])
    exact ne (by funext p; exact congrFun (congrFun zero p.1) p.2)

/-- The nondegeneracy conclusion persists under scalar extension. This allows all
the independent row and column labels to lie in one larger field. -/
theorem extend_detector {E : Type} [Field E] (φ : K →+* E)
    (L : Tournament (Fin n)) (w : Fin n → K)
    (det : (biformMat L w a b).det ≠ 0) : (biformMat L (φ ∘ w) a b).det ≠ 0 := by
  have hmap : φ.mapMatrix (biformMat L w a b) = biformMat L (φ ∘ w) a b := by
    ext i j
    change φ (biformMat L w a b i j) = _
    simp only [biformMat, Matrix.of_apply, lagrangeWeight, map_sum, map_mul, map_pow,
      map_sub, map_inv₀, map_prod, tourEntry_map, Function.comp_apply]
  rw [← hmap, ← RingHom.map_det]
  exact fun h => det (φ.injective (h.trans (map_zero φ).symm))

end Harborth.Tournaments
end

/-! ### DetectorGeneric -/
section
namespace Harborth.Tournaments
open TrivSqZeroExt
variable {n : ℕ}
abbrev Velocity (K : Type) [Field K] := Derivation ℤ K K

private theorem split_deriv {K : Type} [Field K] (F : K →+* TrivSqZeroExt K K)
    (h : ∀ x, (F x).fst = x) : ∃ D : Derivation ℤ K K, ∀ x, D x = (F x).snd := by
  let d := ((sndHom K K).toAddMonoidHom.comp F.toAddMonoidHom).toIntLinearMap
  refine ⟨{ toLinearMap := d, map_one_eq_zero' := ?_, leibniz' := ?_ }, fun x => rfl⟩
  · change (F 1).snd = 0
    rw [map_one,snd_one]
  · intro x y
    change (F (x*y)).snd = x • (F y).snd + y • (F x).snd
    rw [map_mul,snd_mul,h,h]
    simp [mul_comm]

/-- Give the rational function field arbitrary velocities at its generators.
A dual-number substitution lifts through localization because its first
component is the canonical inclusion of the polynomial ring. -/
theorem generic_velocity (v : Fin n → GenField n (ZMod 2)) :
    ∃ D : Velocity (GenField n (ZMod 2)),
      ∀ i, D (genNodes n (ZMod 2) i) = v i := by
  let A := MvPolynomial (Fin n) (ZMod 2)
  let K := GenField n (ZMod 2)
  let π := (fstHom K K K).toRingHom
  let g : A →+* TrivSqZeroExt K K := MvPolynomial.eval₂Hom
    ((inlHom K K).comp (genBaseHom n (ZMod 2)))
    (fun i => inl (genNodes n (ZMod 2) i) + inr (v i))
  have hπ : π.comp g = algebraMap A K := by
    apply MvPolynomial.ringHom_ext
    · intro r; rw [RingHom.comp_apply]; unfold g; rw [MvPolynomial.eval₂Hom_C]; rfl
    · intro i; rw [RingHom.comp_apply]; unfold g; rw [MvPolynomial.eval₂Hom_X']; simp [π, genNodes]; rfl
  have unit : ∀ y : nonZeroDivisors A, IsUnit (g y.val) := by
    intro y
    rw [isUnit_iff_isUnit_fst]
    change IsUnit ((π.comp g) y.val)
    rw [hπ]
    exact IsLocalization.map_units K y
  let F : K →+* TrivSqZeroExt K K := IsLocalization.lift unit
  have hF : π.comp F = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    apply RingHom.ext; intro x
    simp only [RingHom.comp_apply,RingHom.id_apply,F,IsLocalization.lift_eq]
    exact DFunLike.congr_fun hπ x
  obtain ⟨D,e⟩ := split_deriv F (fun x => DFunLike.congr_fun hF x)
  refine ⟨D, fun i => ?_⟩
  rw [e]
  change ((IsLocalization.lift unit : K →+* TrivSqZeroExt K K)
    (algebraMap A K (MvPolynomial.X i))).snd = v i
  rw [IsLocalization.lift_eq]; unfold g; rw [MvPolynomial.eval₂Hom_X']; simp

noncomputable def momentVelocity (n a : ℕ) : Velocity (GenField n (ZMod 2)) :=
  (generic_velocity (fun i => lagWt (genNodes n (ZMod 2)) i * genNodes n (ZMod 2) i ^ a)).choose

theorem momentVelocity_act (n a : ℕ) (i : Fin n) :
    momentVelocity n a (genNodes n (ZMod 2) i) =
      lagWt (genNodes n (ZMod 2)) i * genNodes n (ZMod 2) i ^ a :=
  (generic_velocity (fun i => lagWt (genNodes n (ZMod 2)) i * genNodes n (ZMod 2) i ^ a)).choose_spec i

theorem generic_extended_test {a b : ℕ} (ha : 2*a ≤ n) (hb : 2*b+1 ≤ n)
    (L : Tournament (Fin n)) (S : Fin n → Fin n → GenField n (ZMod 2)) :
    let w := genNodes n (ZMod 2)
    let d := momentVelocity n (2*a) (phiTable L w S)
    momentVelocity n (2*b+1) d + (if 2*b+1=n then 1 else 0 : GenField n (ZMod 2)) * d =
    (∑ i, ∑ j, tourEntry (K := GenField n (ZMod 2)) (L.adj i j) * lagWt w i * lagWt w j *
      (w i + w j) * S i j * (w j ^ b * w i ^ a)) ^ 2 := by
  let _ := charP_genField_zmod2 n
  exact extended_test (genNodes_injective n (ZMod 2)) ha hb
    (momentVelocity n (2*a)) (momentVelocity n (2*b+1))
    (momentVelocity_act _ _) (momentVelocity_act _ _) L S

open Harborth.Detectors

end Harborth.Tournaments
end

/-! ### BalancedBox -/
section
namespace Harborth.Tournaments.Balanced
open Harborth.Detectors
noncomputable section
variable {K : Type} [Field K] {r s a b n : ℕ} {f g : K → K → K}

def Box (r s : ℕ) (f : K → K → K) :=
  ∃ c : Fin r × Fin s → K, ∀ x y, f x y = ∑ p, c p * x ^ p.1.val * y ^ p.2.val

lemma Box.of_zero (h : r = 0 ∨ s = 0) (hf : Box r s f) : f = 0 := by
  obtain ⟨c,e⟩ := hf
  funext x y
  rcases h with rfl|rfl <;> simp [e]

lemma Box.monoTerm (k : K) (i : Fin r) (j : Fin s) :
    Box r s (fun x y => k * x ^ i.val * y ^ j.val) := by
  refine ⟨fun p => if p = (i,j) then k else 0, ?_⟩
  intro x y; simp [ite_mul]

lemma Box.sum {ι : Type} [Fintype ι] (t : ι → K → K → K) (h : ∀ i, Box r s (t i)) :
    Box r s (fun x y => ∑ i, t i x y) := by
  choose c hc using h
  refine ⟨fun p => ∑ i, c i p, ?_⟩
  intro x y
  simp only [hc, Finset.sum_mul]
  exact Finset.sum_comm

lemma Box.add (hf : Box r s f) (hg : Box r s g) :
    Box r s (fun x y => f x y + g x y) := by
  obtain ⟨c,e⟩ := hf
  obtain ⟨d,j⟩ := hg
  exact ⟨fun p => c p + d p,fun x y => by simp [e,j,add_mul,Finset.sum_add_distrib]⟩

lemma Box.enlarge (hf : Box r s f) (hr : r ≤ a) (hs : s ≤ b) : Box a b f := by
  obtain ⟨c,e⟩ := hf
  rw [show f = _ from funext fun x => funext fun y => e x y]
  exact Box.sum (fun p x y => c p * x ^ p.1.val * y ^ p.2.val)
    fun p => Box.monoTerm (c p) (p.1.castLE hr) (p.2.castLE hs)

lemma Box.shift (hf : Box r s f) : Box (r+1) s (fun x y => x * f x y) := by
  obtain ⟨c,e⟩ := hf
  have h := Box.sum (fun p : Fin r × Fin s => fun x y => c p * x ^ p.1.succ.val * y ^ p.2.val)
    fun p => Box.monoTerm (c p) p.1.succ p.2
  convert h using 1
  funext x y
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.val_succ,pow_succ]; ring

lemma Box.flip (hf : Box r s f) : Box s r (fun x y => f y x) := by
  obtain ⟨c,e⟩ := hf
  refine ⟨fun p => c p.swap, ?_⟩
  intro x y
  dsimp only; rw [e]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => by simp; ring

lemma Box.factor [CharP K 2] {w : Fin n → K} (hw : Function.Injective w)
    (hf : Box (r+1) (s+1) f) (h : r+s < n) (d : ∀ i, f (w i) (w i) = 0) :
    ∃ g, Box r s g ∧ ∀ x y, f x y = (x+y) * g x y := by
  obtain ⟨c,e⟩ := hf
  have eq (x y) : f x y = evalBivar c x y := e x y
  have diag (i) : evalBivar c (w i) (w i) = 0 := (eq _ _).symm.trans (d i)
  by_cases hs : s = 0
  · have z := (bivar_factor_diag h hw c diag).1 hs
    refine ⟨0,⟨0,by simp⟩,?_⟩
    simp [eq,z,evalBivar]
  by_cases hr : r = 0
  · have dd (i) : evalBivar (fun p : Fin (s+1) × Fin (r+1) => c p.swap) (w i) (w i) = 0 := by
      rw [← diag i]
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => by simp; ring
    have z := (bivar_factor_diag (by omega : s+r<n) hw _ dd).1 hr
    have cz : c = 0 := funext fun p => congrFun z p.swap
    refine ⟨0,⟨0,by simp⟩,?_⟩
    simp [eq,cz,evalBivar]
  obtain ⟨t,ht,_⟩ := (bivar_factor_diag h hw c diag).2 (by omega) (by omega)
  refine ⟨fun x y => ∑ p, t p * x ^ p.1.val * y ^ p.2.val, ⟨t,fun _ _ => rfl⟩, ?_⟩
  intro x y; rw [eq,ht,char2_sub_eq_add]

lemma symmetric_quotient [CharP K 2] (h : ∀ x y, f x y = (x+y)*g x y)
    (s : ∀ x y, f x y = f y x) : ∀ x y, g x y = g y x := by
  intro x y
  by_cases e : x = y
  · rw [e]
  have ne : x+y ≠ 0 := by rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr e
  apply mul_left_cancel₀ ne
  rw [← h,s,add_comm x y, ← h]

end
end Harborth.Tournaments.Balanced
end

/-! ### BalancedForm -/
section
namespace Harborth.Tournaments.Balanced
open Harborth.Detectors
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n a b r s : ℕ}
  {w : Fin n → K} {f g : K → K → K}

def B (L : Tournament (Fin n)) (w : Fin n → K) (f g : K → K → K) :=
  ∑ i, ∑ j, tourEntry (K:=K) (L.adj i j) * lagWt w i * lagWt w j *
    (w i + w j) * f (w i) (w j) * g (w j) (w i)

omit [CharP K 2] in
lemma moment (hw : Function.Injective w) (hf : Box (a+1) (b+1) f)
    (hg : Box (r+1) (s+1) g) (h : b+r+3 ≤ n) (x : K) :
    ∑ j, lagWt w j * (x + w j) * f x (w j) * g (w j) x = 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  simp only [hp,hq,Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  have h₁ : u.2.val + v.1.val + 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have h₂ : u.2.val + v.1.val + 1 + 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have e (j : Fin n) : lagWt w j * (x+w j) * (p u * x ^ u.1.val * w j ^ u.2.val) *
      (q v * w j ^ v.1.val * x ^ v.2.val) =
      (lagWt w j * w j ^ (u.2.val + v.1.val) * x +
       lagWt w j * w j ^ (u.2.val + v.1.val+1)) *
        (p u * x ^ u.1.val * q v * x ^ v.2.val) := by simp only [pow_add,pow_one]; ring
  simp_rw [e]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    lagWt_sum_pow_zero hw h₁,lagWt_sum_pow_zero hw h₂]; ring

omit [CharP K 2] in
lemma split (L : Tournament (Fin n)) (d : Fin n → Fin n → K) (hd : ∀ i, d i i = 0) :
    (∑ i, ∑ j, tourEntry (K:=K) (L.adj i j) * (d i j + d j i)) =
    ∑ i, ∑ j, d i j := by
  simp only [mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => tourEntry (K:=K) (L.adj i j) * d j i)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [e,hd]
  rw [← add_mul,tourEntry_add_complete L e,one_mul]

lemma symm (L : Tournament (Fin n)) (hw : Function.Injective w)
    (hf : Box (a+1) (b+1) f) (hg : Box (a+1) (b+1) g) (h : a+b+3 ≤ n) :
    B L w f g = B L w g f := by
  let d (i j : Fin n) := lagWt w i * lagWt w j * (w i+w j) *
      f (w i) (w j) * g (w j) (w i)
  have z : (∑ i, ∑ j, d i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have p := congrArg (lagWt w i * ·) (moment hw hf hg (by omega) (w i))
    simpa only [d,Finset.mul_sum, mul_assoc,mul_zero] using p
  apply sub_eq_zero.mp
  rw [char2_sub_eq_add,← z,← split L d (fun i => by simp [d,char2_add_self])]
  unfold B
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold d; ring

lemma orthogonal (L : Tournament (Fin n)) (hw : Function.Injective w)
    (hf : Box (a+1) (a+1) f) (hg : Box (a+1) (a+1) g) (h : a+a+3 ≤ n)
    (sf : ∀ x y, f x y = f y x) (sg : ∀ x y, g x y = g y x) :
    B L w (fun x y => (x+y)*f x y) g = 0 := by
  let d (i j : Fin n) := w i * lagWt w i * lagWt w j * (w i+w j) *
      f (w i) (w j) * g (w j) (w i)
  have z : (∑ i, ∑ j, d i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have p := congrArg (w i * lagWt w i * ·) (moment hw hf hg h (w i))
    simpa only [d,Finset.mul_sum,mul_assoc,mul_zero] using p
  rw [← z,← split L d (fun i => by simp [d,char2_add_self])]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [d]
  rw [sf (w j) (w i),sg (w i) (w j)]
  ring

end
end Harborth.Tournaments.Balanced
end

/-! ### BalancedRadical -/
section
namespace Harborth.Tournaments.Balanced
open Harborth.Detectors
noncomputable section
abbrev F (n : ℕ) := GenField n (ZMod 2)
abbrev W (n : ℕ) := genNodes n (ZMod 2)
variable {n a b : ℕ} {L : Tournament (Fin n)} {f g : F n → F n → F n}

def Rad (L : Tournament (Fin n)) (a b : ℕ) (f : F n → F n → F n) :=
  ∀ g, Box (a+1) (b+1) g → B L (W n) f g = 0

def phi (L : Tournament (Fin n)) (f : F n → F n → F n) :=
  phiTable L (W n) (fun i j => f (W n i) (W n j))

lemma from_phi (size : a+b+3=n) (lo : b ≤ a) (hi : a ≤ b+2) (z : phi L f = 0) :
    Rad L a b f := by
  rintro g ⟨c,e⟩
  have aux (p : Fin (a+1) × Fin (b+1)) :
      B L (W n) f (fun x y => x^p.1.val * y^p.2.val) = 0 := by
    have h := generic_extended_test (by omega : 2*p.2.val ≤ n) (by omega : 2*p.1.val+1 ≤ n)
      L (fun i j => f (W n i) (W n j))
    dsimp only at h
    unfold phi W at z
    rw [z,map_zero,map_zero,mul_zero,add_zero] at h
    exact sq_eq_zero_iff.mp h.symm
  have eq : B L (W n) f g = ∑ p, c p * B L (W n) f (fun x y => x^p.1.val * y^p.2.val) := by
    simp only [B,e,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
  simp [eq,aux]

lemma swap_rad (size : a+b+3=n) (hf : Box (a+1) (b+1) f) (rad : Rad L a b f)
    (hg : Box (a+1) (b+1) g) : B L (W n) g f = 0 := by
  let _ := charP_genField_zmod2 n
  rw [symm L (genNodes_injective _ _) hg hf size.le]
  exact rad g hg

lemma diagonal (size : a+b+3=n) (hf : Box (a+1) (b+1) f) (rad : Rad L a b f) :
    ∀ i, f (W n i) (W n i) = 0 := by
  let _ := charP_genField_zmod2 n
  obtain ⟨c,hc⟩ := hf
  have eq : f = evalBivar c := funext fun x => funext fun y => hc x y
  subst f
  have h : (biformMat L (W n) a b).mulVec c = 0 := by
    apply dotProduct_eq_zero
    intro p
    rw [dotProduct_comm,biformMat_quad]
    have hz := swap_rad size (f:=evalBivar c) ⟨c,hc⟩ rad (g:= evalBivar p) ⟨p,fun _ _ => rfl⟩
    simpa only [B,char2_sub_eq_add,lagWt_eq_lagrangeWeight] using hz
  exact biform_diag_zero_of_ker size L c h

lemma phi_expr (L : Tournament (Fin n)) (sf : ∀ x y, f x y = f y x) :
    B L (W n) (fun x y => (x+y)*(x*f x y)) f = phi L f := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [sf (W n j) (W n i)]
  ring

lemma phi_factor (L : Tournament (Fin n)) (sf : ∀ x y, f x y = f y x)
    (h : ∀ x y, g x y = (x+y)*f x y) :
    B L (W n) (fun x y => x*f x y) g = phi L f := by
  rw [← phi_expr L sf]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [h]
  ring

end
end Harborth.Tournaments.Balanced
end

/-! ### BalancedDescent -/
section
namespace Harborth.Tournaments.Balanced
open Harborth.Detectors
noncomputable section
variable {n a b : ℕ} {L : Tournament (Fin n)} {f : F n → F n → F n}

theorem phi_injective (size : a+b+3=n) (lo : b ≤ a) (hi : a ≤ b+2)
    {r s : ℕ} (hr : r ≤ a) (hs : s ≤ b+1) (hf : Box r s f) (sf : ∀ x y, f x y = f y x)
    (z : phi L f = 0) : f = 0 := by
  let _ := charP_genField_zmod2 n
  induction r generalizing f s with
  | zero => exact hf.of_zero (.inl rfl)
  | succ r ih =>
    cases s with
    | zero => exact hf.of_zero (.inr rfl)
    | succ s =>
      have rad := from_phi size lo hi z
      have big := hf.enlarge (by omega : r+1 ≤ a+1) (by omega : s+1 ≤ b+1)
      have d := diagonal size big rad
      obtain ⟨g,hg,eq⟩ := hf.factor (genNodes_injective _ _) (by omega) d
      have sg := symmetric_quotient eq sf
      have test := swap_rad size big rad (hg.shift.enlarge (by omega) (by omega))
      rw [phi_factor L sg eq] at test
      have gz := ih (by omega) (by omega) hg sg test
      funext x y
      simp [eq,gz]

lemma split_h {K : Type} [Field K] [CharP K 2] {w : Fin n → K}
    {h : K → K → K} (hw : Function.Injective w) (deg : a+a < n)
    (hh : Box (a+1) (a+1) h) :
    ∃ u v, Box (a+1) (a+1) u ∧ Box a a v ∧
      (∀ x y, u x y = u y x) ∧ (∀ x y, v x y = v y x) ∧
      (∀ x y, h x y = u x y + x*v x y) := by
  obtain ⟨v,hv,e⟩ := (hh.add hh.flip).factor hw deg (fun i => char2_add_self _)
  have sv := symmetric_quotient e (fun x y => add_comm _ _)
  refine ⟨fun x y => h x y + x*v x y,v,hh.add (hv.shift.enlarge le_rfl (by omega)),
    hv,?_,sv,?_⟩
  · intro x y
    have t : h x y + h y x = (x+y)*v x y := e x y
    rw [add_mul] at t
    dsimp only
    rw [sv y x]
    apply sub_eq_zero.mp
    rw [char2_sub_eq_add,add_add_add_comm,t,char2_add_self]
  · intro x y; simp [add_assoc,char2_add_self]

theorem trivial_radical (size : a+b+3=n) (lo : b ≤ a) (hi : a ≤ b+2)
    (hf : Box (a+1) (b+1) f) (rad : Rad L a b f) : f = 0 := by
  let _ := charP_genField_zmod2 n
  have hw := genNodes_injective n (ZMod 2)
  obtain ⟨h,hh,eq⟩ := hf.factor hw (by omega) (diagonal size hf rad)
  suffices h = 0 by funext x y; simp [eq,this]
  have hh' := hh.enlarge le_rfl lo
  cases a with
  | zero => exact hh.of_zero (.inl rfl)
  | succ a =>
    obtain ⟨u,v,hu,hv,su,sv,decomp⟩ := split_h hw (by omega) hh'
    have orth := orthogonal L hw hu (hv.enlarge (by omega) (by omega)) (by omega) su sv
    have e : B L (W n) f v = B L (W n) (fun x y => (x+y)*u x y) v + phi L v := by
      rw [← phi_expr L sv]
      unfold B
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eq,decomp]
      ring
    have vz : phi L v = 0 := by
      rw [rad _ (hv.enlarge (by omega) (by omega)),orth,zero_add] at e
      exact e.symm
    have vzero := phi_injective size lo hi (by omega) (by omega) hv sv vz
    have he : h = u := by funext x y; simp [decomp,vzero]
    subst h
    have test := swap_rad size hf rad (hh.shift.enlarge (by omega) (by omega))
    rw [phi_factor L su eq] at test
    exact phi_injective size lo hi le_rfl (by omega) hh su test

end
end Harborth.Tournaments.Balanced
end

/-! ### BalancedDetector -/
section
namespace Harborth.Tournaments
open Harborth.Detectors Harborth.Tournaments.Balanced
variable {n a b : ℕ}

theorem balanced_forward (size : a+b+3=n) (lo : b ≤ a) (hi : a ≤ b+2)
    (L : Tournament (Fin n)) : DetectorHolds L a b := by
  let _ := charP_genField_zmod2 n
  have good : (biformMat L (genNodes n (ZMod 2)) a b).det ≠ 0 := by
    apply (rowTest_iff _ _).mpr
    intro f hf
    have hfbox : Box (a+1) (b+1) (evalBiv f) :=
      ⟨Function.uncurry f, fun x y => by simp only [evalBiv,Fintype.sum_prod_type]; rfl⟩
    have rad : Rad L a b (evalBiv f) := by
      rintro g ⟨c,hc⟩
      have e : g = evalBiv (Function.curry c) := by
        funext x y
        rw [hc,Fintype.sum_prod_type]; rfl
      rw [e]
      simpa only [rowTest,B,W,char2_sub_eq_add] using hf (Function.curry c)
    have z := trivial_radical size lo hi hfbox rad
    apply transitive_detector_nondegenerate size (genNodes_injective n (ZMod 2))
    intro g
    simp [transitiveForm,z]
  exact ⟨good,biform_rat_of_char2_det_ne_zero L good⟩

theorem balanced_detector (size : a+b+3=n) (lo : b ≤ a+2) (hi : a ≤ b+2)
    (L : Tournament (Fin n)) : DetectorHolds L a b := by
  by_cases h : b ≤ a
  · exact balanced_forward size h hi L
  have p := balanced_forward (show b+a+3=n by omega) (by omega) lo (reverseTournament L)
  exact ⟨(biformMat_det_ne_zero_iff_reverse L _ a b).mpr p.1,
         (biformMat_det_ne_zero_iff_reverse L _ a b).mpr p.2⟩

end Harborth.Tournaments
end
