import EvenTranslateStage
import SevenTraceDefs
/-! Translated system at order two, card 119 equations (2) and (3). -/
namespace Harborth.EvenStage.OddTwo
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

abbrev Arr (K : Type) (a d : ℕ) := Box K a d

def eval (J : Arr K a d) (u s v y : K) := val J u v s y

def Side (a d f g e h : ℕ) : Prop :=
  let b := f+1-d
  let t := e+b+1-a
  f+t ≤ d+1 ∧ f+t+g+2 ≤ 2*d ∧ f+t+h+3 ≤ a+d

def Cap (a d f g e h : ℕ) : Prop :=
  e+h+2 ≤ 2*a ∧ Side a d f g e h ∧ Side a d g f h e

structure Fits (D : Data K (2*a+1) (2*d)) (J : Arr K a d) : Prop where
  cap : ∀ i j k l, J i j k l ≠ 0 → Cap a d i.val j.val k.val l.val
  alt : Alt4 J
  cross : ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    eval J (D.u i) (D.x p) (D.u j) (D.x q) = 0
  keys : ∀ c : ℕ, c ≤ 2 → ∀ p q k l : ℕ, p+c < d → q < d+c →
    k+c ≤ a → l ≤ a+c →
    D.quad D.lift (fun u s v y => (u+v)*(s+y)*eval J u s v y*u^p*v^q*s^k*y^l) = 0

end
end Harborth.EvenStage.OddTwo
