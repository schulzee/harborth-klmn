import EightTests
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]

abbrev Arr (K : Type) := Box K 4 5
abbrev Row := Fin 9
abbrev Col := Fin 10

def eval (J : Arr K) (u s v y : K) := val J u v s y

def Cap (f g e h : ℕ) : Prop :=
  f+g ≤ 8 ∧ e+h ≤ 6 ∧ f+h ≤ 6 ∧ e+g ≤ 6

structure Fits (D : Data K 9 10) (J : Arr K) : Prop where
  cap : ∀ i j k l, J i j k l ≠ 0 → Cap i.val j.val k.val l.val
  alt : Alt4 J
  cross : ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    eval J (D.u i) (D.x p) (D.u j) (D.x q) = 0
  keys : ∀ c : ℕ, c ≤ 2 → ∀ p q k l : ℕ, p+c < 5 → q < 5+c →
    k+c ≤ 4 → l ≤ 4+c →
    D.quad D.lift (fun u s v y => (u+v)*(s+y)*eval J u s v y*u^p*v^q*s^k*y^l) = 0


def hmask (D : Data K 9 10) (r : Row) (t : Col) (p : Row) (j : Col) (q : Row) :=
  D.bit p t q j ^^ D.bit r t q j
def vmask (D : Data K 9 10) (r : Row) (i j : Col) (q : Row) := D.bit r i q j

def HH (D : Data K 9 10) (r : Row) (t : Col) (F : K → K → K → K) :=
  ∑ p, ∑ q, ∑ j, lagrangeWeight D.x p * lagrangeWeight D.x q * lagrangeWeight D.u j *
    (if hmask D r t p j q then 1 else 0) * F (D.x p) (D.u j) (D.x q)

def VV (D : Data K 9 10) (r : Row) (F : K → K → K → K) :=
  ∑ i, ∑ j, ∑ q, lagrangeWeight D.u i * lagrangeWeight D.u j * lagrangeWeight D.x q *
    (if vmask D r i j q then 1 else 0) * F (D.u i) (D.u j) (D.x q)

def rowStrip (J : Arr K) (e : ℕ) (u v y : K) :=
  ∑ i, ∑ j, ∑ k, ∑ l, if k.val = e then J i j k l * u^i.val * v^j.val * y^l.val else 0

def colStrip (J : Arr K) (f : ℕ) (s v y : K) :=
  ∑ i, ∑ j, ∑ k, ∑ l, if i.val = f then J i j k l * s^k.val * v^j.val * y^l.val else 0

end
end Harborth.EvenStage.Ten

