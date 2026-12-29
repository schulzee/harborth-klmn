import Mathlib
/-! §§9.17–19. n is the distance p−d to the cutoff. A path that
has reached subscript zero still advances until n vanishes. -/
namespace Harborth.Even47.Compare
open Finset
variable {k : Type} [CommSemiring k]

def paths (f : ℕ → ℕ → k) (m n q : ℕ) :=
  ∑ r ∈ range (n-m), ((m+r).choose m : k) * f (n-m-1-r) (q+r)

theorem at_zero (f : ℕ → ℕ → k) (n q : ℕ) :
    paths f 0 (n+1) q = f n q + paths f 0 n (q+1) := by
  simp only [paths, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [sum_range_succ',add_comm]
  simp only [Nat.add_zero,Nat.sub_zero, Nat.add_sub_cancel]
  congr 1
  exact sum_congr rfl fun r _ => by rw [show n-(r+1)=n-1-r by omega,show q+(r+1)=q+1+r by omega]

theorem next (f : ℕ → ℕ → k) (m n q : ℕ) :
    paths f (m+1) (n+1) q = paths f (m+1) n (q+1) + paths f m n q := by
  by_cases h : n ≤ m
  · simp [paths,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (show n ≤ m+1 by omega)]
  have t : n-m = n-(m+1)+1 := by omega
  unfold paths
  rw [Nat.succ_sub_succ_eq_sub,t,sum_range_succ',sum_range_succ' _ (n-(m+1))]
  simp only [Nat.add_zero,Nat.choose_self,Nat.cast_one,one_mul]
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [show m+1+(r+1)=m+r+1+1 by omega, Nat.choose_succ_succ,
      show m+r+1=m+1+r by omega, show m+(r+1)=m+1+r by omega,
      Nat.cast_add,add_mul]
  simp only [show q+(r+1)=q+1+r by omega,
    show n-(m+1)+1-1-(r+1)=n-(m+1)-1-r by omega]
  rw [add_comm]

/-- Uniqueness of the finite response recursion, with an arbitrary local
error f at subscript zero. Only states reachable from the starting point
need the recursion. -/
theorem propagation (f : ℕ → ℕ → k) (E : ℕ → ℕ → ℕ → k) (M N Q : ℕ)
    (endpt : ∀ m q, m ≤ M → q ≤ N+Q → E m 0 q = 0)
    (bottom : ∀ n q, n < N → n+1+q ≤ N+Q →
      E 0 (n+1) q = f n q + E 0 n (q+1))
    (step : ∀ m n q, m < M → n < N → n+1+q ≤ N+Q →
      E (m+1) (n+1) q = E (m+1) n (q+1) + E m n q) :
    E M N Q = paths f M N Q := by
  suffices ∀ n ≤ N, ∀ m ≤ M, ∀ q, n+q ≤ N+Q → E m n q = paths f m n q from
    this N le_rfl M le_rfl Q le_rfl
  intro n
  induction n with
  | zero =>
    intro _ m hm q hq
    rw [endpt m q hm (by omega)]
    simp [paths]
  | succ n ih =>
    intro hn m hm q hq
    cases m with
    | zero => rw [bottom n q hn hq,at_zero,ih (by omega) 0 hm _ (by omega)]
    | succ m =>
      rw [step m n q hm hn hq,next,ih (by omega) _ hm _ (by omega),
        ih (by omega) m (by omega) q (by omega)]

#print axioms propagation
end Harborth.Even47.Compare
