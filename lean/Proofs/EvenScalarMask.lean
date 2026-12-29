import EvenScalarDegrees
/-! #204, §6. The separable terms of a path mask disappear by Lagrange
summation. Only off-diagonal values matter for a diagonal-zero test. -/
namespace Harborth.EvenScalar
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {N M : ℕ}

structure Grid (K : Type) [Field K] (N M : ℕ) where
  s : Fin N → K
  u : Fin M → K
  hs : Function.Injective s
  hu : Function.Injective u
  row : 2 ≤ N
  col : 2 ≤ M

namespace Grid
variable (G : Grid K N M)

def wt (p q : Fin N) (j : Fin M) :=
  lagrangeWeight G.s p * lagrangeWeight G.s q * lagrangeWeight G.u j

theorem wt_ne (p q : Fin N) (j : Fin M) : G.wt p q j ≠ 0 :=
  mul_ne_zero (mul_ne_zero (lagrangeWeight_ne_zero G.hs p) (lagrangeWeight_ne_zero G.hs q))
    (lagrangeWeight_ne_zero G.hu j)

def H (φ : Mask K N M) (P : Tri K) :=
  ∑ q, ∑ p, ∑ j, G.wt p q j * φ p q j * P (G.s p) (G.u j) (G.s q)

theorem H_add (φ ψ : Mask K N M) (P : Tri K) :
    G.H (φ + ψ) P = G.H φ P + G.H ψ P := by
  simp only [H,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem free_col (A : Fin N → Fin N → K) {P : Tri K} (h : Box (N-2) (M-2) (N-2) P) :
    G.H (fun p q _ => A p q) P = 0 := by
  unfold H
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
  have z := (h.middle (G.s p) (G.s q)).sum G.hu G.col
  rw [← mul_zero (lagrangeWeight G.s p * lagrangeWeight G.s q * A p q),← z,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold wt; ring

theorem free_target (B : Fin N → Fin M → K) {P : Tri K} (h : Box (N-2) (M-2) (N-2) P) :
    G.H (fun p _ j => B p j) P = 0 := by
  unfold H
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have z := (h.last (G.s p) (G.u j)).sum G.hs G.row
  rw [← mul_zero (lagrangeWeight G.s p * lagrangeWeight G.u j * B p j),← z,Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by unfold wt; ring

theorem free_source (C : Fin N → Fin M → K) {P : Tri K} (h : Box (N-2) (M-2) (N-2) P) :
    G.H (fun _ q j => C q j) P = 0 := by
  unfold H
  apply Finset.sum_eq_zero
  intro q _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have z := (h.first (G.u j) (G.s q)).sum G.hs G.row
  rw [← mul_zero (lagrangeWeight G.s q * lagrangeWeight G.u j * C q j),← z,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by unfold wt; ring

def Split (φ F : Mask K N M) :=
  ∃ (A : Fin N → Fin N → K) (B C : Fin N → Fin M → K),
    ∀ p q j, p ≠ q → φ p q j = A p q + B p j + C q j + F p q j

theorem visible {φ F : Mask K N M} (split : Split φ F) {P : Tri K}
    (bounds : Box (N-2) (M-2) (N-2) P) (diag : ∀ x v, P x v x = 0) :
    G.H φ P = G.H F P := by
  obtain ⟨A,B,C,eq⟩ := split
  let L : Mask K N M := fun p q _ => A p q
  let R : Mask K N M := fun p _ j => B p j
  let S : Mask K N M := fun _ q j => C q j
  trans G.H (L + R + S + F) P
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne p q with rfl | ne
    · simp [diag]
    rw [eq _ _ _ ne]
    rfl
  · rw [H_add,H_add,H_add,G.free_col A bounds,G.free_target B bounds,G.free_source C bounds]
    simp

#print axioms visible
end Grid
end
end Harborth.EvenScalar
