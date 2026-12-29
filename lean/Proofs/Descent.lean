import TransitiveDetector
import Mathlib.Tactic

namespace Harborth.Two
open Polynomial Harborth.Paper1

variable {K : Type} [Field K] {m n u v : ℕ}
abbrev Table (K : Type) [Field K] (u v : ℕ) := BivPoly K[X][X] u v

noncomputable def row (p : Table K u v) (a : K) : BivPoly K u v :=
  fun i j => ((p i j).eval X).eval a

/-- K2mn Lemma 3.3, from the ordinary-row tests to zero. Each coefficient
    in u,v is a polynomial in y over K[x]. The set S represents the kernel
    with its slice and degree constraints. Division stability is explicit. -/
theorem descent (nodes : Fin m → K) (distinct : Function.Injective nodes)
    (cols : Fin m → Fin n → K) (hc : ∀ r, Function.Injective (cols r))
    (hsum : u + v + 3 = n) (S : Set (Table K u v))
    (degree : ∀ p ∈ S, ∀ i j, ((p i j).eval X).natDegree < m)
    (tests : ∀ p ∈ S, ∀ r g, transitiveForm (cols r) (row p (nodes r)) g = 0)
    (divide : ∀ p ∈ S, ∀ q : Table K u v, (∀ i j, p i j = (X - C X) * q i j) → q ∈ S)
    (p : Table K u v) (hp : p ∈ S) : p = 0 := by
  funext i j
  suffices ∀ k : ℕ, ∀ f ∈ S, (f i j).natDegree = k → f i j = 0 from this _ p hp rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro f hf hk
    have vanish (r) : row f (nodes r) = 0 :=
      transitive_detector_nondegenerate hsum (hc r) (tests f hf r)
    have factor (a b) : X - C (X : K[X]) ∣ f a b := by
      apply dvd_iff_isRoot.mpr
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ distinct
      · exact fun r => congrFun (congrFun (vanish r) a) b
      · simpa using degree f hf a b
    choose q eq using factor
    by_contra ne
    have nq : q i j ≠ 0 := by
      intro e
      exact ne (by rw [eq, e, mul_zero])
    rw [eq, natDegree_mul (X_sub_C_ne_zero _) nq, natDegree_X_sub_C] at hk
    exact nq (ih _ (by omega) q (divide f hf q eq) rfl)

#print axioms descent
end Harborth.Two
