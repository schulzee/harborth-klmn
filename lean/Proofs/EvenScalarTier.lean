import EvenScalarShift
namespace Harborth.EvenScalar
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}

def Tier (F : Coeff K) (b k l : ℕ) :=
  ∀ r < b, ∀ m < b, F (r+1) m (k+1) l + F r (m+1) (k+1) l =
    F (r+1) m k (l+1) + F r (m+1) k (l+1)

theorem Tier.exchange {F : Coeff K} {b k l : ℕ} (t : Tier F b k l)
    (p q : ℕ) (h : p ≤ b) (lt : q < p) :
    F p q (k+1) l + F q p (k+1) l = F p q k (l+1) + F q p k (l+1) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases eq : p = q
    · subst q; exact t p h p h
    have mid : F p (q+1) (k+1) l + F (q+1) p (k+1) l =
        F p (q+1) k (l+1) + F (q+1) p k (l+1) := by
      by_cases e : p = q+1
      · rw [e,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero]
      exact ih (q+1) (by omega) (by omega)
    linear_combination t p h q (by omega) + t q (by omega) p h - mid

def StageA (a d : ℕ) (F : Coeff K) (Z : ℕ → ℕ → ℕ → K) :=
  ∀ p ≤ d, ∀ q < d, ∀ k ≤ a, ∀ l ≤ a, k+l < 2*a →
    Z p q (k+l) = F p q k l + F q p k l

def Tiers (a d : ℕ) (F : Coeff K) :=
  ∀ c ≤ 2, ∀ k < a-c, ∀ l < a+c, Tier F (d-c) k l

theorem extend_A {F : Coeff K} {Z : ℕ → ℕ → ℕ → K}
    (st : StageA a d F Z) (tiers : Tiers a d F) (ha : 3 ≤ a)
    (p q k l : ℕ) (hp : p ≤ d) (hq : q < p) (hk : k ≤ a-3)
    (hl : l ≤ a+2) (hpl : p+l ≤ a+d) (sum : k+l < 2*a) :
    Z p q (k+l) = F p q k l + F q p k l := by
  by_cases lo : l ≤ a
  · exact st p hp q (by omega) k (by omega) l lo sum
  have one (x : ℕ) (hx : x ≤ a-2) (ht : p ≤ d-1) :
      Z p q (x+(a+1)) = F p q x (a+1) + F q p x (a+1) := by
    rw [← (tiers 1 (by omega) x (by omega) a (by omega)).exchange p q ht hq,
      show x+(a+1) = x+1+a by omega]
    exact st p hp q (by omega) _ (by omega) _ (by omega) (by omega)
  by_cases he : l = a+1
  · subst l; exact one k (by omega) (by omega)
  rw [show l = a+1+1 by omega,
    ← (tiers 2 (by omega) k (by omega) (a+1) (by omega)).exchange p q (by omega) hq,
    show k+(a+1+1) = k+1+(a+1) by omega]
  exact one _ (by omega) (by omega)

#print axioms extend_A
end
end Harborth.EvenScalar
