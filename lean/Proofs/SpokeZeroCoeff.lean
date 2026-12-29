import SpokeBasis
namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Polynomial
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

structure LeadingSpokes (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (F0 F1 : Index a d h → Index a d h → K) : Prop where
  ne : F0 ≠ 0
  sym : ∀ p q, F0 p q = F0 q p
  diag : ∀ p, F0 p p = 0
  zero : ∀ i j u v, Pencil.Meets D (Pencil.starC i u) (Pencil.starC j v) →
    ∑ p, ∑ q, F0 p q * e0 p (G.w u) (z i) * e0 q (G.w v) (z j) = 0
  first : ∀ i j u v, Pencil.Meets D (Pencil.starC i u) (Pencil.starC j v) →
    ∑ p, ∑ q, (F1 p q * e0 p (G.w u) (z i) * e0 q (G.w v) (z j) +
      F0 p q * e1 p G u (z i) * e0 q (G.w v) (z j) +
      F0 p q * e0 p (G.w u) (z i) * e1 q G v (z j)) = 0

structure Leading (G : Grid K 3 (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars 3 (2*d) (2*h+1))
    (F0 F1 : Index 1 d h → Index 1 d h → K) : Prop extends LeadingSpokes G z D F0 F1 where
  mixed : ∀ i u v, Pencil.Meets D (Pencil.starC i u) (.inl v) →
    ∑ p, ∑ q, F0 p q * e0 p (G.w u) (z i) * g0 q (G.t v.2) (G.s v.1) = 0
  grid : ∀ v w, Pencil.Meets D (.inl v) (.inl w) →
    ∑ p, ∑ q, F0 p q * g0 p (G.t v.2) (G.s v.1) * g0 q (G.t w.2) (G.s w.1) = 0

theorem mul_one_coeff (p q : K[X]) :
    (p*q).coeff 1 = p.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1 := by
  rw [coeff_mul,Finset.Nat.antidiagonal_succ]
  simp [add_comm]

theorem poly_const (p q : K[X]) :
    (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by simp [coeff_mul]

theorem pow_linear (z : K) (n : ℕ) :
    ((1 + X*C z)^n).coeff 0 = 1 ∧ ((1 + X*C z)^n).coeff 1 = n * z := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ,poly_const,mul_one_coeff,ih.1,ih.2]
    simp [add_mul,coeff_one]

#print axioms pow_linear
end
end Harborth.BasePaper.Spoke
