import OddTwoDefs
namespace Harborth.EvenStage.OddTwo.Late
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

def bounds (a d i f g e h : ℕ) :=
  e+i ≤ a+1 ∧ h+i ≤ a+1 ∧ Cap a d f g (e+i) h ∧ Cap a d f g e (h+i)

def cap (i : ℕ) (J : Arr K a d) :=
  ∀ p q k l, J p q k l ≠ 0 → bounds a d i p.val q.val k.val l.val

def sym (J : Arr K a d) := ∀ p q k l, J p q k l = J q p l k

def div (J B : Arr K a d) := ∀ u s v y, eval J u s v y = (s+y)*eval B u s v y

variable (D : Data K (2*a+1) (2*d))

def cross (J : Arr K a d) :=
  ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    eval J (D.u i) (D.x p) (D.u j) (D.x q) = 0

def common (J : Arr K a d) := ∀ p u v, eval J u (D.x p) v (D.x p) = 0

def E (J : Arr K a d) (p q k l : ℕ) :=
  D.quad D.lift (fun u s v y => (u+v)*eval J u s v y*u^p*v^q*s^k*y^l)

def square (J : Arr K a d) :=
  ∀ p k l : ℕ, p < d → k ≤ a → l ≤ a → E D J p p k l = 0

def Low (J : Arr K a d) :=
  ∀ f g k l : ℕ, f+4 ≤ d → g < d → k ≤ a → k+l ≤ 2*a → E D J f g k l = 0

def Closed (J : Arr K a d) :=
  ∀ p q k l : ℕ, p ≤ d → q < d → k ≤ a → l ≤ a →
    D.quad D.lift (fun u s v y => eval J u s v y * s^k * y^l * (u^p*v^q + u^q*v^p)) = 0

def Previous (J : Arr K a d) := ∃ A, div A J ∧ Closed D A

end
end Harborth.EvenStage.OddTwo.Late
