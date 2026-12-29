import Even47Table

/-! Definition of the one-grid spaces in §4. Matrices act on monomial coefficients. -/
namespace Harborth.Even47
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

def error (N : ℕ) : ℕ := (50 + 10 * Nat.clog 2 (2*N^2)) * N^3

/-- Theorem 3 target, with both sides multiplied by two. -/
def OneGrid : Prop := ∀ {a d : ℕ}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d,
  (twiceSigma D : ℤ) ≤ 2 * (excess D + error (max a d))

theorem sigma_le (D : B1 a d) (j : ℕ) :
    sigma D j ≤ 2 * ((a-j) * ((d-j)*(a+d))) := by
  have h := add_le_add (spaceA D j).finrank_le (spaceB D j).finrank_le
  simpa [sigma, Box, finrank_pi, two_mul] using h

theorem sigma_zero (D : B1 a d) (j : ℕ) (hj : min a d ≤ j) : sigma D j = 0 := by
  have h := sigma_le D j
  rcases min_le_iff.mp hj with ha | hd
  · simpa [Nat.sub_eq_zero_of_le ha] using h
  · simpa [Nat.sub_eq_zero_of_le hd] using h

#print axioms sigma_le
#print axioms sigma_zero
end
end Harborth.Even47
