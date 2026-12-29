import EvenScalarTest
namespace Harborth.EvenScalar
open Polynomial
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

/-- A polynomial that vanishes identically annihilates every coefficient
functional, even if degrees occur more than once. -/
theorem moments_of_identity [Infinite K] {ι : Type} [Fintype ι]
    (c : ι → K) (r : ι → ℕ) (h : ∀ x, (∑ i, c i * x ^ r i) = 0)
    (f : ℕ → K) : (∑ i, c i * f (r i)) = 0 := by
  classical
  have z : (∑ i, monomial (r i) (c i)) = (0:K[X]) := by
    apply Polynomial.funext
    intro x
    simpa only [eval_finsetSum,eval_monomial,eval_zero] using h x
  let s := Finset.univ.image r
  calc
    _ = ∑ i, ∑ t ∈ s, (monomial (r i) (c i)).coeff t * f t := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single_of_mem (r i) (Finset.mem_image_of_mem r (Finset.mem_univ i))]
      · simp
      intro t _ nt
      simp [coeff_monomial,nt.symm]
    _ = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← finsetSum_coeff, z]
      simp

namespace Grid
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

theorem H_sum {ι : Type} [Fintype ι] (P : ι → Tri K) :
    G.H φ (fun x v y => ∑ i, P i x v y) = ∑ i, G.H φ (P i) := by
  unfold H
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i q => ∑ p, ∑ j,
    G.wt p q j * φ p q j * P i (G.s p) (G.u j) (G.s q))]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm (f := fun i p => ∑ j, G.wt p q j * φ p q j * P i (G.s p) (G.u j) (G.s q))]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

theorem H_add_tri (P Q : Tri K) :
    G.H φ (fun x v y => P x v y + Q x v y) = G.H φ P + G.H φ Q := by
  simp only [H,mul_add,Finset.sum_add_distrib]

def mom (U : Tri K) (q e h : ℕ) :=
  G.H φ (fun x v y => U x v y * (x^e * v^q * y^h))

theorem mom_term (U : Tri K) (e g h : ℕ) (c : K) :
    G.H φ (fun x v y => y * (U x v y * term c e g h x v y)) =
      c * G.mom φ U g e (h+1) := by
  simp only [H,mom,term,Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => by ring

variable [CharP K 2]
def Extended (U : Tri K) :=
  ∀ k ≤ a, ∀ m < d, ∀ l ≤ a+1, G.bracket φ U k m l = 0

theorem move_one {U : Tri K} (ext : G.Extended φ U)
    (k m l : ℕ) (hk : k ≤ a) (hm : m < d) (hl : l ≤ a+1) :
    G.mom φ U m (k+1) l = G.mom φ U m k (l+1) := by
  rw [← sub_eq_zero, CharTwo.sub_eq_add]
  unfold mom
  rw [← H_add_tri,← ext k hk m hm l hl]
  unfold bracket
  congr 1
  funext x v y
  ring

theorem move {U : Tri K} (ext : G.Extended φ U)
    (m : ℕ) (hm : m < d) (e h : ℕ) (he : e ≤ a+1) (hh : h ≤ a+2) :
    G.mom φ U m e h = G.mom φ U m (e+h-(a+2)) (min (e+h) (a+2)) := by
  induction e generalizing h with
  | zero => rw [Nat.zero_add,Nat.sub_eq_zero_of_le hh,min_eq_left hh]
  | succ e ih =>
    by_cases top : h = a+2
    · rw [show e.succ+h-(a+2) = e.succ by omega,min_eq_right (by omega),← top]
    rw [G.move_one φ ext e m h (by omega) hm (by omega),ih (h+1) (by omega) (by omega),
      show e.succ+h = e+(h+1) by omega]

#print axioms move
end Grid
end
end Harborth.EvenScalar
