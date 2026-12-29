import EvenTranslateStage
import SevenTraceDefs
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {m : ℕ}

abbrev Poly (K : Type) (m : ℕ) := Fin 2 → Fin (m-2) → K
abbrev Arr (K : Type) (m : ℕ) := Box K m 4

def value (P : Poly K m) (u y : K) :=
  ∑ i, ∑ j, P i j * u^i.val * y^j.val

def eval (J : Arr K m) (u s v y : K) := val J u v s y

def V (D : Data K (2*m+1) 8) (M : Fin (2*m+1) → Fin 8 → Fin 8 → Bool)
    (F : K → K → K → K) :=
  ∑ i, ∑ j, ∑ a, lagrangeWeight D.u i * lagrangeWeight D.u j * lagrangeWeight D.x a *
    (if M a i j then 1 else 0) * F (D.u i) (D.u j) (D.x a)

def emom (D : Data K (2*m+1) 8) (M : Fin (2*m+1) → Fin 8 → Fin 8 → Bool)
    (P : Poly K m) :=
  ∀ t l : ℕ, t ≤ 5 → l ≤ m+2 →
    V D M (fun u v y => (u+v) * (u^2 * value P u y) * v^t * y^l) = 0

def Cap (m : ℕ) (f g e h : ℕ) : Prop :=
  f+g ≤ 6 ∧ e+h+2 ≤ 2*m ∧ f+h ≤ m+1 ∧ e+g ≤ m+1 ∧
  e ≤ f+m-1 ∧ h ≤ g+m-1 ∧ e+f ≤ m+4 ∧ h+g ≤ m+4

structure Fits (D : Data K (2*m+1) 8) (J : Arr K m) : Prop where
  cap : ∀ i j k l, J i j k l ≠ 0 → Cap m i.val j.val k.val l.val
  alt : Alt4 J
  cross : ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    eval J (D.u i) (D.x p) (D.u j) (D.x q) = 0
  keys : ∀ c : ℕ, c ≤ 2 → ∀ p q k l : ℕ, p+c < 4 → q < 4+c →
    k+c ≤ m → l ≤ m+c →
    D.quad D.lift (fun u s v y => (u+v)*(s+y)*eval J u s v y*u^p*v^q*s^k*y^l) = 0

def strip (J : Arr K m) (e : ℕ) (u v y : K) :=
  ∑ i, ∑ j, ∑ k, ∑ l, if k.val = e then J i j k l * u^i.val * v^j.val * y^l.val else 0

end
end Harborth.EvenStage.Eight
