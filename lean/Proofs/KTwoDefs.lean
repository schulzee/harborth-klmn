import Descent
import Two
import DegreeTwo
namespace Harborth.Two
open Polynomial Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}
abbrev Row (m : ℕ) := Fin (m+2)
abbrev Cell (m n : ℕ) := Row m × Row n
abbrev T (K : Type) [Field K] (n : ℕ) := Table K (n/2) ((n-1)/2)
structure Labels (K : Type) [Field K] (m n : ℕ) where
  x : Row m → K
  w : Row n → K
  hx : Function.Injective x
  hw : Function.Injective w
  a : Row m
  b : Row m
  s : Row n
  t : Row n
  ab : a ≠ b
  st : s ≠ t

def atXY (p : T K n) (x y : K) : BivPoly K (n/2) ((n-1)/2) :=
  fun i j => ((p i j).eval (C y)).eval x

def value (p : T K n) (x u y v : K) := evalBiv (atXY p x y) u v

def sample (L : Labels K m n) (p : T K n) (e f : Cell m n) :=
  value p (L.x e.1) (L.w e.2) (L.x f.1) (L.w f.2)

def Slice (L : Labels K m n) (p : T K n) : Prop :=
  ∀ x u y v, (x = L.x L.b ∨ y = L.x L.a) → (u = L.w L.s ∨ v = L.w L.t) →
    value p x u y v = 0

def Bounded (m : ℕ) (p : T K n) := ∀ i j, Box (m/2) ((m-1)/2) (p i j)
structure Crossings (m n c : ℕ) where
  e : Fin c → Cell m n
  f : Fin c → Cell m n
  rows : ∀ i, (e i).1 ≠ (f i).1
  cols : ∀ i, (e i).2 ≠ (f i).2
variable {c : ℕ}
def coords (L : Labels K m n) (D : Crossings m n c) (p : T K n) : Coordinates K c :=
  (fun i => sample L p (D.e i) (D.f i), fun i => sample L p (D.f i) (D.e i))
def wt (L : Labels K m n) (e : Cell m n) :=
  lagrangeWeight L.x e.1 * lagrangeWeight L.w e.2
def kernel (L : Labels K m n) (p q : T K n) (e f : Cell m n) :=
  wt L e * wt L f * (L.x e.1 - L.x f.1) * (L.w e.2 - L.w f.2) *
    sample L p e f * sample L q f e
def testK (L : Labels K m n) (p : T K n) (l r : K[X])
    (g : BivPoly K (n/2) ((n-1)/2)) (e f : Cell m n) :=
  wt L e * wt L f * (L.w e.2 - L.w f.2) * sample L p e f *
    l.eval (L.x e.1) * r.eval (L.x f.1) * evalBiv g (L.w f.2) (L.w e.2)
def Balanced (_L : Labels K m n) (A : Cell m n → Cell m n → K) : Prop :=
  (∀ i f, ∑ j, A (i,j) f = 0) ∧ (∀ j f, ∑ i, A (i,j) f = 0) ∧
  (∀ i e, ∑ j, A e (i,j) = 0) ∧ (∀ j e, ∑ i, A e (i,j) = 0)
end
end Harborth.Two
