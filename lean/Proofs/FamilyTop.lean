import FamilyIncidence

/- The rest of the top incidence lemma and its two uses in the paper.
   Pole indices m,n are the half-sizes: 2m+1 rows and 2n columns. -/
namespace Harborth.Family
open Polynomial
variable {K : Type} [Field K] {m n a b d e : ℕ}

/-- At top order the zero cap removes one slot. When m≥n, the nodes
    x are the 2n columns and y are the 2m+1 rows. Otherwise reverse
    the roles. The remaining variable z is respectively Y or X. -/
structure Data (K : Type) [Field K] (a b d e : ℕ) where
  x : Fin a → K
  y : Fin b → K
  p : K[X][X]
  nz : p ≠ 0
  deg : cap p d e
  inc : Incidence x y p

abbrev Right (K : Type) [Field K] (m n : ℕ) := Data K (2*n) (2*m+1) (m+n) (m-n)
abbrev Left (K : Type) [Field K] (m n : ℕ) := Data K (2*m+1) (2*n) (m+n) (n-m)

theorem rightFactor (h : n ≤ m) (w : Right K m n) :
    n < m ∧ ∃ f : K[X][X], f ≠ 0 ∧
      w.p = C (nodePoly w.x) * ((X - C X) * f) ∧ cap f (m-n-1) (m-n-1) := by
  have hp : cap w.p (2*n+(m-n)) (m-n) := by
    rw [show 2*n+(m-n) = m+n by omega]; exact w.deg
  obtain ⟨_,u,q⟩ := factor w.inc w.nz hp (by omega)
  exact ⟨by omega,q⟩

theorem leftFactor (h : m < n) (w : Left K m n) :
    m+1 < n ∧ ∃ f : K[X][X], f ≠ 0 ∧
      w.p = C (nodePoly w.x) * ((X - C X) * f) ∧ cap f (n-m-2) (n-m-1) := by
  have hp : cap w.p (2*m+1+(n-m-1)) (n-m) := by
    rw [show 2*m+1+(n-m-1) = m+n by omega]; exact w.deg
  obtain ⟨u,_,q⟩ := factor w.inc w.nz hp (by omega)
  exact ⟨by omega,q⟩

/-- On an eleven-by-eight grid the quotient is a nonzero scalar. -/
theorem scalar (w : Right K 5 4) :
    ∃ c : K, c ≠ 0 ∧ w.p = C (nodePoly w.x) * ((X - C X) * C (C c)) := by
  obtain ⟨_,f,nz,eq,h⟩ := rightFactor (by decide) w
  have outer := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h.2)
  have inner := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (h.1 0))
  have cf : f = C (C ((f.coeff 0).coeff 0)) := outer.trans (congrArg C inner)
  refine ⟨(f.coeff 0).coeff 0,?_,eq.trans ?_⟩
  · intro zero
    rw [zero, map_zero, map_zero] at cf
    exact nz cf
  · exact congrArg (fun t => C (nodePoly w.x) * ((X - C X) * t)) cf

/-- §3 free orders. For each term let τ be its valuation and c,c'
    its signed indices. This records the constraints of a term attaining
    the negative extreme of the leading grid support. -/
structure Leading (m n h L g : ℕ) where
  τ : ℤ
  c : ℤ
  c' : ℤ
  spoke : ℤ
  grid : ℤ
  grid_eq : grid = τ + max (-c) 0 + max (-c') 0
  spoke_le : spoke ≤ τ + max c 0 + max c' 0
  gap_eq : (g : ℤ) = spoke - grid
  gap_pos : 0 < g
  ord_pos : 0 < L
  extreme : c = -(L : ℤ)
  first : -(h : ℤ) ≤ c
  index : ℕ
  second : c' ≤ (min index m : ℕ) - (index - n : ℕ)

theorem supportGap (h L g : ℕ) (z : Leading m n h L g) :
    (g : ℤ) ≤ z.c + z.c' ∧ L ≤ h ∧ L+g ≤ m ∧ L+g ≤ n := by
  have a := z.grid_eq
  have b := z.spoke_le
  have c := z.gap_eq
  have d := z.extreme
  have f := z.first
  have r := z.second
  omega

#print axioms rightFactor
#print axioms leftFactor
#print axioms scalar
#print axioms supportGap
end Harborth.Family
