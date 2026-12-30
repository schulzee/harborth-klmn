import Mathlib
import Harborth.Tools.Formula
import Harborth.Tools.Balanced
import Harborth.Tools.Moments
import Harborth.Tables.Cycles
import Harborth.Count.Lists.Lists

/-!
# The count: common tools for one grid: Path
Paper: Section `sec:count`.
Parts: Grid, Moment, Cube, CubeMoment, Deriv, Parity, Phi, PhiFree, Cells, Triangle, Path, CellRank,
Pair, PathSum, Complement, Velocity. Last result: `list_velocity`.
-/

/-! ### Grid -/
section
namespace Harborth.Common
open Finset Module
noncomputable section
variable {a d : ℕ}
abbrev Box (a d j : ℕ) := Fin (a-j) × Fin (d-j) × Fin (a+d)
abbrev Tests (a d j : ℕ) := Fin (a+j) × Fin (d+j) × Fin (a+d)

def moments (D : B1 a d) (j : ℕ) : Matrix (Tests a d j) (Box a d j) (K a d) :=
  Matrix.of fun h i =>
    ∑ p : A a, ∑ q : A d, ∑ t : T a d,
      weight (s (d:=d)) p * weight (u (a:=a)) q * weight lam t *
      algebraMap F (K a d) (D.R (.inl (p,q)) (.inr t)) *
      s p ^ (h.1.val + i.1.val) * u q ^ (h.2.1.val + i.2.1.val) *
      lam t ^ (h.2.2.val + i.2.2.val)

/-- Each row imposes zero on one coefficient of the unassigned variable. -/
def zeroA (a d j : ℕ) : Matrix (A a × Fin (d-j)) (Box a d j) (K a d) :=
  Matrix.of fun r i => if r.2 = i.2.1 then
    s r.1 ^ i.1.val * lam (.inl r.1) ^ i.2.2.val else 0

def zeroB (a d j : ℕ) : Matrix (A d × Fin (a-j)) (Box a d j) (K a d) :=
  Matrix.of fun r i => if r.2 = i.1 then
    u r.1 ^ i.2.1.val * lam (.inr r.1) ^ i.2.2.val else 0

def rhsA (a d j : ℕ) : Matrix (Tests a d j) (Fin (a+j) × A d) (K a d) :=
  Matrix.of fun h r => if h.1 = r.1 then
    u r.2 ^ h.2.1.val * lam (.inr r.2) ^ h.2.2.val else 0

def rhsB (a d j : ℕ) : Matrix (Tests a d j) (Fin (d+j) × A a) (K a d) :=
  Matrix.of fun h r => if h.2.1 = r.1 then
    s r.2 ^ h.1.val * lam (.inl r.2) ^ h.2.2.val else 0

/-- The preimage of the range counts f alone, irrespective of witness multiplicity. -/
def spaceA (D : B1 a d) (j : ℕ) : Submodule (K a d) (Box a d j → K a d) :=
  LinearMap.ker (zeroA a d j).mulVecLin ⊓
    (LinearMap.range (rhsA a d j).mulVecLin).comap (moments D j).mulVecLin

def spaceB (D : B1 a d) (j : ℕ) : Submodule (K a d) (Box a d j → K a d) :=
  LinearMap.ker (zeroB a d j).mulVecLin ⊓
    (LinearMap.range (rhsB a d j).mulVecLin).comap (moments D j).mulVecLin

def sigma (D : B1 a d) (j : ℕ) : ℕ :=
  finrank (K a d) (spaceA D j) + finrank (K a d) (spaceB D j)

def twiceSigma (D : B1 a d) : ℕ :=
  sigma D 0 + 2 * ∑ j ∈ Icc 1 (min a d - 1), sigma D j

theorem sigma_le (D : B1 a d) (j : ℕ) :
    sigma D j ≤ 2 * ((a-j) * ((d-j)*(a+d))) := by
  have h := add_le_add (spaceA D j).finrank_le (spaceB D j).finrank_le
  simpa [sigma, Box, finrank_pi, two_mul] using h

theorem sigma_zero (D : B1 a d) (j : ℕ) (hj : min a d ≤ j) : sigma D j = 0 := by
  have h := sigma_le D j
  rcases min_le_iff.mp hj with ha | hd
  · simpa [Nat.sub_eq_zero_of_le ha] using h
  · simpa [Nat.sub_eq_zero_of_le hd] using h

end
end Harborth.Common
end

/-! ### Moment -/
section
namespace Harborth.Common
open Finset Polynomial Harborth.Tournaments
noncomputable section
variable {ι κ k : Type} [Field k] [CharP k 2]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {x : ι → k} {y : κ → k}

theorem weight_eq (x : ι → k) (i : ι) : weight x i = lagWt x i := by
  simp only [weight, lagWt, CharTwo.sub_eq_add, prod_inv_distrib]

theorem power (hx : Function.Injective x) (b : ℕ) (hb : b < Fintype.card ι) :
    ∑ i, weight x i * x i ^ b = if b+1 = Fintype.card ι then 1 else 0 := by
  let e := (Fintype.equivFin ι).symm
  rw [← e.sum_comp]
  simp_rw [weight_eq, ← lagWt_reindex e x, lagWt_eq_lagrangeWeight]
  exact Weights.wtMoment (hx.comp e.injective) b hb

theorem scalar_test (hx : Function.Injective x) (v : ι → k)
    {h : ℕ} (hh : h ≤ Fintype.card ι) :
    (∀ b < Fintype.card ι - h, ∑ i, weight x i * x i ^ b * v i = 0) ↔
    ∃! P : k[X], P.degree < ↑h ∧ ∀ i, P.eval (x i) = v i := by
  simp_rw [weight_eq]
  rw [Lists.Positive.Filtration.moment_iff hx, Nat.sub_sub_self hh]
  refine ⟨?_, fun e => e.exists⟩
  rintro ⟨P,hP,hv⟩
  refine ⟨P,⟨hP,hv⟩,?_⟩
  rintro Q ⟨hQ,hq⟩
  have le : (h : WithBot ℕ) ≤ ↑(univ : Finset ι).card := by
    simpa using hh
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hx.injOn
    (hQ.trans_le le) (hP.trans_le le) fun i _ => (hq i).trans (hv i).symm

theorem double_power (hx : Function.Injective x) (hy : Function.Injective y)
    {b c : ℕ} (h : b+c < Fintype.card ι + Fintype.card κ - 2) :
    (∑ i, weight x i * x i ^ b) * (∑ j, weight y j * y j ^ c) = 0 := by
  by_cases hb : b+1 < Fintype.card ι
  · rw [power hx b (by omega), if_neg (by omega), zero_mul]
  · rw [power hy c (by omega), if_neg (by omega), mul_zero]

end
end Harborth.Common
end

/-! ### Cube -/
section
namespace Harborth.Common.Cube
open Finset Module LinearMap
noncomputable section
variable {a d j : ℕ}
abbrev Coef (a d j : ℕ) := Box a d j → K a d

end
end Harborth.Common.Cube
end

/-! ### CubeMoment -/
section
namespace Harborth.Common.Cube
open Finset Polynomial
noncomputable section
variable {a d j : ℕ} {D : B1 a d} {f : Coef a d j}
set_option maxHeartbeats 1000000

def value (f : Coef a d j) (r : A a) (q : A d) (z : K a d) : K a d :=
  ∑ i : Box a d j, f i * s r ^ i.1.val * u q ^ i.2.1.val * z ^ i.2.2.val

end
end Harborth.Common.Cube
end

/-! ### Deriv -/
section
namespace Harborth.Common
open Harborth.Tournaments Harborth.Brackets
variable {k : Type} [Field k] [CharP k 2] {b : ℕ} {x : Fin (2*b) → k}

theorem pair_deriv (hx : Function.Injective x) {p q : ℕ} (hp : p ≤ b) (hq : q < b)
    (D E : Derivation ℤ k k)
    (ev : ∀ i, D (x i) = weight x i * x i ^ (2*p))
    (od : ∀ i, E (x i) = weight x i * x i ^ (2*q+1))
    (i j : Fin (2*b)) :
    E (D (weight x i * weight x j * x i)) =
      (weight x i * weight x j * x i ^ p * x j ^ q)^2 := by
  simp_rw [weight_eq, lagWt_eq_lagrangeWeight] at ev od ⊢
  have first := d_even hx (by omega : 2*p ≤ 2*b) D ev i j 1
  simp only [one_pow, mul_one] at first
  rw [first, d_odd hx (by omega : 2*q+1 < 2*b) E od]
  ring

end Harborth.Common
end

/-! ### Parity -/
section
namespace Harborth.Common.Parity
open Harborth.Formula
set_option maxHeartbeats 1200000

def eps (n : ℕ) : ℤ := ↑(n % 2)

theorem eps_two (n : ℕ) : eps (2*n) = 0 := by unfold eps; omega

theorem z_fourfold (n : ℕ) : 4*(z n : ℤ) = (n:ℤ)^2 - 2*n + eps n := by
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h|h
  · generalize n/2 = r at h
    subst n
    rw [z_even, eps_two]
    cases r with
    | zero => norm_num
    | succ r => rw [Nat.succ_sub_one]; push_cast; ring
  · generalize n/2 = r at h
    subst n
    rw [z_odd, show eps (2*r+1) = 1 by unfold eps; omega]
    push_cast
    ring

end Harborth.Common.Parity
end

/-! ### Phi -/
section
namespace Harborth.Common
open Harborth.Detectors Harborth.Tournaments Finset
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {k : ℕ}
abbrev BoxIndex (k : ℕ) := Fin (k-1+1) × Fin (k-2+1)

def phi (w : A k → K) (D : A k → A k → K) :
    Matrix (BoxIndex k) (BoxIndex k) K :=
  Matrix.of fun i j => ∑ p, ∑ q,
    D p q * weight w p * weight w q * (w p + w q) *
    w p ^ (j.1.val + i.2.val) * w q ^ (j.2.val + i.1.val)

omit [CharP K 2] in
theorem phi_add (w : A k → K) (D G : A k → A k → K) :
    phi w (D+G) = phi w D + phi w G := by
  ext i j
  simp only [phi, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, add_mul, sum_add_distrib]

omit [CharP K 2] in
theorem phi_swap (w : A k → K) (D : A k → A k → K) :
    phi w (fun p q => D q p) = (phi w D)ᵀ := by
  ext i j
  simp only [phi, Matrix.of_apply, Matrix.transpose_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

theorem phi_tournament [Algebra F K] (hk : 2 ≤ k) {w : A k → K}
    (hw : AlgebraicIndependent F w) (L : Tournament (A k)) :
    (phi w (fun p q => tourEntry (K := K) (L.adj p q))).det ≠ 0 := by
  have e : phi w (fun p q => tourEntry (K := K) (L.adj p q)) =
      (biformMat L w (k-1) (k-2))ᵀ := by
    ext i j
    simp only [phi, Matrix.of_apply, Matrix.transpose_apply, biformMat, weight_eq,
      lagWt_eq_lagrangeWeight, CharTwo.sub_eq_add]
  rw [e, Matrix.det_transpose]
  let φ : MvPolynomial (A k) F →+* K := (MvPolynomial.aeval w).toRingHom
  have hφ : Function.Injective φ := hw
  let ψ : GenField (2*k) F →+* K := IsFractionRing.lift hφ
  have node : ψ ∘ genNodes (2*k) F = w := by
    funext i
    unfold ψ genNodes
    rw [Function.comp_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X w i
  have det := balanced_detector (a := k-1) (b := k-2) (by omega) (by omega) (by omega) L
  rw [← node]
  exact extend_detector ψ L _ det.1

end
end Harborth.Common
end

/-! ### PhiFree -/
section
namespace Harborth.Common
open Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {k : ℕ}
theorem phi_row (hk : 2 ≤ k) {w : A k → K} (hw : Function.Injective w)
    (f : A k → K) : phi w (fun p _ => f p) = 0 := by
  ext i j
  simp only [phi, Matrix.of_apply, Matrix.zero_apply]
  apply sum_eq_zero
  intro p _
  let b := j.2.val + i.1.val
  have h : b+2 < Fintype.card (A k) := by
    rw [Fintype.card_fin]
    unfold b
    omega
  have z (t : ℕ) (ht : t+1 < Fintype.card (A k)) :
      ∑ q, weight w q * w q ^ t = 0 := by
    rw [power hw t (by omega), if_neg (by omega)]
  let c := f p * weight w p * w p ^ (j.1.val + i.2.val)
  calc
    _ = ∑ q, (c * w p * (weight w q * w q ^ b) +
        c * (weight w q * w q ^ (b+1))) := by
      apply sum_congr rfl
      intro q _
      unfold b c
      ring
    _ = 0 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, z b (by omega), z _ h]; ring

theorem phi_free (hk : 2 ≤ k) {w : A k → K} (hw : Function.Injective w)
    (f g : A k → K) : phi w (fun p q => f p + g q) = 0 := by
  rw [show (fun p q => f p + g q) = (fun p _ => f p) + (fun _ q => g q) from rfl,
    phi_add, phi_row hk hw, zero_add]
  exact (phi_swap w (fun q _ => g q)).trans (by rw [phi_row hk hw, Matrix.transpose_zero])

end
end Harborth.Common
end

/-! ### Cells -/
section
namespace Harborth.Common
open Harborth.Tournaments Harborth.Lists.Positive.Filtration
noncomputable section
variable {C K : Type} [Field K] [Algebra F K] [CharP K 2] {k : ℕ}

def four (R : C → C → A k → A k → F) (b i j : C) (p q : A k) :=
  R i j p q + R i b p q + R b j p q + R b b p q

/-- Only the incident-column and paired rectangle identities are needed. -/
structure Cells (k : ℕ) (C : Type) where
  R : C → C → A k → A k → F
  incident : ∀ i p q, p ≠ q → R i i p q + R i i q p = 1
  rect : ∀ b i j p q r, four R b i j p q + four R b i j p r +
    four R b i j r q + four R b i j r r = 0

namespace Cells
variable (D : Cells k C) (w : A k → K)
def block (i j : C) := phi w (fun p q => algebraMap F K (D.R i j p q))
def X (b j : C) := (D.block w b j).mulVecLin
def Y (b i : C) := (D.block w i b).mulVecLin + (D.block w b b).mulVecLin
def U (b j : C) := graph (D.X w b j)
def V (b i : C) := graph (D.Y w b i)

theorem decomp (hk : 2 ≤ k) (hw : Function.Injective w) (b i j : C) :
    D.X w b j - D.Y w b i = (D.block w i j).mulVecLin := by
  let r : A k := ⟨0,by omega⟩
  let t := four D.R b i j
  have h : D.block w i j + D.block w i b + D.block w b j + D.block w b b = 0 := by
    unfold block
    rw [← phi_add, ← phi_add, ← phi_add]
    convert phi_free hk hw (fun p => algebraMap F K (t p r))
      (fun q => algebraMap F K (t r q + t r r)) using 1
    congr 1
    funext p q
    simp only [Pi.add_apply, ← map_add]
    apply congrArg (algebraMap F K)
    change t p q = t p r + (t r q + t r r)
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add, ← add_assoc, ← add_assoc]
    exact D.rect b i j p q r
  have e : D.block w b j - (D.block w i b + D.block w b b) = D.block w i j := by
    rw [CharTwo.sub_eq_add, eq_comm, ← sub_eq_zero, CharTwo.sub_eq_add]
    convert h using 1
    abel
  rw [← e]
  ext v u
  simp [X,Y]

def tournament (i : C) : Tournament (A k) where
  adj p q := if p = q then 0 else D.R i i p q
  irrefl p := if_pos rfl
  complete p q h := by simp [h,Ne.symm h,D.incident i p q h]

theorem det (hk : 2 ≤ k) (hw : AlgebraicIndependent F w) (i : C) :
    (D.block w i i).det ≠ 0 := by
  have e : D.block w i i = phi w (fun p q => tourEntry (K := K) ((D.tournament i).adj p q)) := by
    ext a b
    simp only [block,phi,Matrix.of_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p = q
    · simp [h,CharTwo.add_self_eq_zero]
    have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases bits (D.R i i p q) with e|e <;> simp [tournament,h,e,tourEntry]
  rw [e]
  exact phi_tournament hk hw _

end Cells
end
end Harborth.Common
end

/-! ### Triangle -/
section
namespace Harborth.Common
open Finset
variable {a d : ℕ}

def triangle (p : A a) (q : A d) : E a d → F :=
  Pi.single (.inl (p,q)) 1 + Pi.single (.inr (.inl p)) 1 + Pi.single (.inr (.inr q)) 1

theorem triangle_sum (p : A a) (q : A d) (f : E a d → F) :
    ∑ e, triangle p q e * f e =
      f (.inl (p,q)) + f (.inr (.inl p)) + f (.inr (.inr q)) := by
  simp [triangle,Pi.single_apply,add_mul,sum_add_distrib,ite_mul]

theorem triangle_cycle (p : A a) (q : A d) : boundary (triangle p q) = 0 := by
  funext v
  have h := triangle_sum p q (fun e => if v ∈ Common.ends e then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [boundary,h,Pi.zero_apply]
  rcases v with _| (p'|q')
  · simp [Common.ends,CharTwo.add_self_eq_zero]
  · by_cases e : p' = p <;> simp [Common.ends,e,CharTwo.add_self_eq_zero]
  · by_cases e : q' = q <;> simp [Common.ends,e,CharTwo.add_self_eq_zero]

def deviation (D : B1 a d) (p : A a) (q : A d) (e : E a d) : F :=
  D.R (.inl (p,q)) e + D.R (.inr (.inl p)) e + D.R (.inr (.inr q)) e

theorem path_deviation (D : B1 a d) (p r : A a) (i q : A d) :
    deviation D p i (.inl (r,q)) =
    deviation D p i (.inr (.inl r)) + deviation D p i (.inr (.inr q)) := by
  have h := D.cycles _ _ (triangle_cycle p i) (triangle_cycle r q)
  rw [sum_comm] at h
  simp_rw [mul_right_comm (triangle p i _) (triangle r q _), mul_comm _ (triangle r q _),
    ← mul_sum,triangle_sum] at h
  change deviation D p i (.inl (r,q)) + deviation D p i (.inr (.inl r)) +
    deviation D p i (.inr (.inr q)) = 0 at h
  rw [add_assoc] at h
  exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact h)

end Harborth.Common
end

/-! ### Path -/
section
namespace Harborth.Common.Path
open Finset
noncomputable section
variable {a d : ℕ} {k : Type} [Field k] [Algebra F k]

abbrev Grid (k : Type) (a d : ℕ) := A a → A d → k
def cycle (y : Grid k a d) :=
  (∀ r, ∑ q, y r q = 0) ∧ (∀ q, ∑ r, y r q = 0)

def applyGrid (y f : Grid k a d) := ∑ r, ∑ q, y r q * f r q

omit [Algebra F k] in
theorem separated {y : Grid k a d} (hy : cycle y) (g : A a → k) (h : A d → k) :
    applyGrid y (fun r q => g r + h q) = 0 := by
  simp only [applyGrid,mul_add,sum_add_distrib]
  rw [sum_comm (f := fun r q => y r q * h q)]
  simp only [← sum_mul,hy.1,hy.2,zero_mul,sum_const_zero,add_zero]

def entry (D : B1 a d) (p : A a) (i : A d) (r : A a) (q : A d) : k :=
  algebraMap F k (D.R (.inl (p,i)) (.inl (r,q)))

def via (D : B1 a d) (p : A a) (i : A d) (r : A a) (q : A d) : k :=
  algebraMap F k (D.R (.inr (.inl p)) (.inl (r,q))) +
  algebraMap F k (D.R (.inr (.inr i)) (.inl (r,q)))

omit [Algebra F k] in
theorem add_grid (y f g : Grid k a d) :
    applyGrid y (fun r q => f r q + g r q) = applyGrid y f + applyGrid y g := by
  simp only [applyGrid,mul_add,sum_add_distrib]

theorem replace [CharP k 2] (D : B1 a d) (p : A a) (i : A d)
    {y : Grid k a d} (hy : cycle y) :
    applyGrid y (entry D p i) = applyGrid y (via D p i) := by
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add, ← add_grid]
  have eq (r : A a) (q : A d) :
      entry D p i r q + via D p i r q (k:=k) =
      algebraMap F k (deviation D p i (.inr (.inl r))) +
      algebraMap F k (deviation D p i (.inr (.inr q))) := by
    rw [← map_add, ← path_deviation]
    simp only [entry,via,deviation,map_add,add_assoc]
  simp_rw [eq]
  exact separated hy _ _

theorem transpose_entry (D : B1 a d) (p r : A a) (i q : A d) :
    D.R (.inl (p,i)) (.inl (r,q)) + D.R (.inl (r,q)) (.inl (p,i)) =
      (if p = r then 1 else 0) + (if i = q then 1 else 0) := by
  by_cases hp : p = r <;> by_cases hi : i = q
  · subst r; subst q; simp [CharTwo.add_self_eq_zero]
  · subst r; rw [D.incident _ _ (by simp [hi]) (by simp [Common.ends])]
    simp [hi]
  · subst q; rw [D.incident _ _ (by simp [hp]) (by simp [Common.ends])]
    simp [hp]
  · rw [D.separate _ _ (by simp [Common.ends,Ne.symm hp,Ne.symm hi]),CharTwo.add_self_eq_zero]
    simp [hp,hi]

theorem reverse [CharP k 2] (D : B1 a d) (p : A a) (i : A d)
    {y : Grid k a d} (hy : cycle y) :
    applyGrid y (fun r q => entry D r q p i) = applyGrid y (entry D p i) := by
  symm
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add, ← add_grid]
  simp only [entry, ← map_add, transpose_entry]
  simp only [map_add]
  exact separated hy (fun r => algebraMap F k (if p = r then 1 else 0))
    (fun q => algebraMap F k (if i = q then 1 else 0))

end
end Harborth.Common.Path
end

/-! ### CellRank -/
section
namespace Harborth.Common.Cells
open Harborth.Lists.Positive.Filtration Module Finset
noncomputable section
variable {C K : Type} [Field K] [Algebra F K] [CharP K 2] {k : ℕ}
variable (D : Cells k C) (w : A k → K)

theorem disjoint (hk : 2 ≤ k) (hw : AlgebraicIndependent F w) (b i : C) :
    Disjoint (D.U w b i) (D.V w b i) := by
  apply graph_disjoint
  rw [D.decomp w hk hw.injective]
  exact Matrix.mulVec_injective_of_det_ne_zero (D.det w hk hw i)

def hits (i j : C) := univ.filter fun z : A k × A k =>
  z.1 ≠ z.2 ∧ D.R i j z.1 z.2 = 1

omit [CharP K 2] [Algebra F K] in
def ev (z : A k × A k) (i : BoxIndex k) :=
  w z.1 ^ i.1.val * w z.2 ^ i.2.val

theorem image (i j : C) (v : BoxIndex k → K) :
    ∃ c : A k × A k → K, (D.block w i j).mulVecLin v =
      ∑ z ∈ D.hits i j, c z • ev w z.swap := by
  refine ⟨fun z => weight w z.1 * weight w z.2 * (w z.1 + w z.2) *
    ∑ l, ev w z l * v l, ?_⟩
  funext l
  simp only [block,phi,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct, Matrix.of_apply,
    hits, sum_filter,sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.sum_apply,ite_apply, Pi.zero_apply, Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases he : p = q
  · simp [he,CharTwo.add_self_eq_zero]
  have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases bits (D.R i j p q) with h|h
  · simp [h]
  simp only [h,ne_eq,he,not_false_eq_true,and_self,if_true,map_one]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  simp only [ev,Prod.swap_prod_mk,pow_add]
  ring

theorem cost (hk : 2 ≤ k) (hw : AlgebraicIndependent F w) (b i j : C) :
    Fintype.card (BoxIndex k) ≤
      finrank K ↥(D.U w b j ⊓ D.V w b i) + (D.hits i j).card := by
  have e := graph_inter (D.X w b j) (D.Y w b i)
  rw [D.decomp w hk hw.injective] at e
  rw [← e]
  refine Nat.add_le_add_left ?_ _
  let f : (↥(D.hits i j) → K) →ₗ[K] (BoxIndex k → K) :=
    { toFun := fun c => ∑ t, c t • ev w t.val.swap
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,mul_smul] }
  have sub : LinearMap.range (D.block w i j).mulVecLin ≤ LinearMap.range f := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨c,hc⟩ := D.image w i j v
    refine ⟨fun t => c t,?_⟩
    rw [hc]
    exact Finset.sum_attach _ (fun t => c t • ev w t.swap)
  have sz := LinearMap.finrank_range_add_finrank_ker f
  rw [finrank_pi,Fintype.card_coe] at sz
  have := Submodule.finrank_mono sub
  omega

end
end Harborth.Common.Cells
end

/-! ### Pair -/
section
namespace Harborth.Common.Path
open Finset
noncomputable section
variable {a d : ℕ} {k : Type} [Field k] [Algebra F k] [CharP k 2]

abbrev Kernel (k : Type) (a d : ℕ) := A a → A d → Grid k a d
def pair (M : Kernel k a d) (x y : Grid k a d) :=
  applyGrid x fun p i => applyGrid y (M p i)

omit [Algebra F k] [CharP k 2] in
theorem exchange (M : Kernel k a d) (x y : Grid k a d) :
    pair M x y = pair (fun p i r q => M r q p i) y x := by
  let t (e f : A a × A d) := x e.1 e.2 * (y f.1 f.2 * M e.1 e.2 f.1 f.2)
  calc
    _ = ∑ e, ∑ f, t e f := by simp only [pair,applyGrid,t,Fintype.sum_prod_type,mul_sum]
    _ = ∑ f, ∑ e, t e f := sum_comm
    _ = _ := by
      simp only [t,Fintype.sum_prod_type,pair,applyGrid,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [CharP k 2] in
theorem via_zero (D : B1 a d) {x : Grid k a d} (hx : cycle x) (y : Grid k a d) :
    pair (via D) x y = 0 := by
  rw [exchange]
  unfold pair
  have h (p : A a) (i : A d) : applyGrid x (fun r q => via D r q p i) = 0 :=
    separated hx (fun r => algebraMap F k (D.R (.inr (.inl r)) (.inl (p,i))))
      (fun q => algebraMap F k (D.R (.inr (.inr q)) (.inl (p,i))))
  simp_rw [h]
  simp [applyGrid]

theorem split (D : B1 a d) (x y : Grid k a d) (h : cycle x ∨ cycle y) :
    pair (entry D) x y = pair (via D) x y + pair (via D) y x := by
  rcases h with hx|hy
  · rw [via_zero D hx,zero_add,exchange]
    unfold pair
    simp_rw [reverse D _ _ hx, replace D _ _ hx]
  · rw [via_zero D hy,add_zero]
    unfold pair
    simp_rw [replace D _ _ hy]

def mon (s : A a → k) (u : A d → k) (b c : ℕ) : Grid k a d :=
  fun p i => (weight s p * s p ^ b) * (weight u i * u i ^ c)

omit [Algebra F k] in
theorem mon_cycle {s : A a → k} {u : A d → k} (hs : Function.Injective s)
    (hu : Function.Injective u) {b c : ℕ} (hb : b+2 ≤ 2*a) (hc : c+2 ≤ 2*d) :
    cycle (mon s u b c) := by
  have z {n : ℕ} {v : A n → k} (hv : Function.Injective v) {e : ℕ}
      (he : e+2 ≤ 2*n) : ∑ i, weight v i * v i ^ e = 0 := by
    have hcard : Fintype.card (A n) = 2*n := Fintype.card_fin _
    rw [power hv e (by omega),if_neg (by omega)]
  constructor
  · intro r
    simp only [mon,← mul_sum,z hu hc,mul_zero]
  · intro q
    simp only [mon,← sum_mul,z hs hb,zero_mul]

end
end Harborth.Common.Path
end

/-! ### PathSum -/
section
namespace Harborth.Common.Path
open Finset
noncomputable section

structure Powers where
  u : ℕ
  s : ℕ
  v : ℕ
  y : ℕ

def Powers.flip (p : Powers) : Powers := ⟨p.v,p.y,p.u,p.s⟩
def short (a d e f : ℕ) := e+2 ≤ 2*a ∧ f+2 ≤ 2*d

theorem threshold {a d : ℕ} {p : Powers} (h₁ : p.u+p.v < 4*d-2)
    (h₂ : p.s+p.y < 4*a-2) (h₃ : p.u+p.y < 2*(a+d)-2)
    (h₄ : p.s+p.v < 2*(a+d)-2) :
    short a d p.s p.u ∨ short a d p.y p.v := by unfold short; omega

variable {a d : ℕ} {k I : Type} [Field k] [Algebra F k] [CharP k 2]
    {s : A a → k} {u : A d → k}

end
end Harborth.Common.Path
end

/-! ### Complement -/
section
namespace Harborth.Common.Compare
open Finset
noncomputable section
variable {a d : ℕ} {k : Type} [Field k] [Algebra F k] [CharP k 2]

omit [Algebra F k] [CharP k 2] in
theorem off_swap (f : A d → A d → k) :
    ∑ b, ∑ t ∈ univ.erase b, f b t = ∑ b, ∑ t ∈ univ.erase b, f t b := by
  simp only [← filter_ne',sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> grind

end
end Harborth.Common.Compare
end

/-! ### Velocity -/
section
namespace Harborth.Common
open TrivSqZeroExt
noncomputable section
abbrev Velocity (k : Type) [Field k] := Derivation ℤ k k
abbrev Rat (ι : Type) := FractionRing (MvPolynomial ι (ZMod 2))
def variableNode {ι : Type} (i : ι) : Rat ι :=
  algebraMap (MvPolynomial ι (ZMod 2)) (Rat ι) (MvPolynomial.X i)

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
theorem velocity {ι : Type} (v : ι → Rat ι) :
    ∃ D : Velocity (Rat ι),
      ∀ i, D (variableNode i) = v i := by
  let A := MvPolynomial ι (ZMod 2)
  let K := Rat ι
  let π := (fstHom K K K).toRingHom
  let g : A →+* TrivSqZeroExt K K := MvPolynomial.eval₂Hom
    ((inlHom K K).comp ((algebraMap A K).comp (MvPolynomial.C : ZMod 2 →+* A)))
    (fun i => inl (variableNode i) + inr (v i))
  have hπ : π.comp g = algebraMap A K := by
    apply MvPolynomial.ringHom_ext
    · intro r; rw [RingHom.comp_apply]; unfold g; rw [MvPolynomial.eval₂Hom_C]; rfl
    · intro i; rw [RingHom.comp_apply]; unfold g; rw [MvPolynomial.eval₂Hom_X']; simp [π, variableNode]; rfl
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

/-- Vary exactly the selected list. All other generators remain fixed. -/
theorem list_velocity {ι α : Type} [Fintype α] [DecidableEq α]
    (e : α ↪ ι) (h : ℕ) :
    ∃ D : Velocity (Rat ι),
      (∀ i, D (variableNode (e i)) =
        weight (variableNode ∘ e) i * variableNode (e i) ^ h) ∧
      ∀ j ∉ Set.range e, D (variableNode j) = 0 := by
  classical
  let v := fun i => weight (variableNode ∘ e) i * variableNode (e i) ^ h
  obtain ⟨D,hD⟩ := velocity (Function.extend e v (fun _ => 0))
  refine ⟨D,fun i => ?_,fun j hj => ?_⟩
  · rw [hD, e.injective.extend_apply]
  · rw [hD, Function.extend_apply' _ _ _ hj]

end
end Harborth.Common
end
