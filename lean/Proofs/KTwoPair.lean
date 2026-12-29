import KTwoDivide
import KTwoBalance
import KTwoPerm
import Isolation
import KTwoEmbed
namespace Harborth.Two
open Harborth.Paper1 Polynomial
noncomputable section
variable {K : Type} [Field K] {m n c : ℕ} {L : Labels K m n} {D : Crossings m n c}
abbrev Matrix2 (K : Type) (m n : ℕ) := Cell m n → Cell m n → K

structure Clean (L : Labels K m n) (A : Matrix2 K m n) : Prop where
  col : ∀ i k j, A (i,j) (k,j) = 0
  first : ∀ f, A (L.a,L.t) f = 0 ∧ A (L.b,L.s) f = 0
  second : ∀ e, A e (L.a,L.t) = 0 ∧ A e (L.b,L.s) = 0
  mix : ∀ i j, A (L.a,j) (i,L.s) = 0 ∧ A (i,L.s) (L.a,j) = 0 ∧
    A (L.b,j) (i,L.t) = 0 ∧ A (i,L.t) (L.b,j) = 0
  special : ∀ j k, A (L.a,j) (L.a,k) = 0 ∧ A (L.b,j) (L.b,k) = 0

def star (A : Matrix2 K m n) (i : Row m) (σ : Equiv.Perm (Row n)) :=
  ∑ j, ∑ k, if σ.symm j < σ.symm k then A (i,j) (i,k) else 0

structure RibbonData (L : Labels K m n) (D : Crossings m n c) where
  ord : Fin m → Row m
  inj : Function.Injective ord
  left : ∀ i, L.a ≠ ord i
  right : ∀ i, L.b ≠ ord i
  perm : Fin m → Equiv.Perm (Row n)
  contract : ∀ A, Balanced L A → Clean L A →
    (∑ i, (A (D.e i) (D.f i) + A (D.f i) (D.e i))) +
      (∑ i, star A (ord i) (perm i)) = 0
