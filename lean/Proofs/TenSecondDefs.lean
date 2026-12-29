import TenShape
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col) {J B : Arr K}

def E (J : Arr K) (p q k l : ℕ) :=
  D.quad D.lift (fun u s v y => (u+v) * eval J u s v y * u^p * v^q * s^k * y^l)

def Low (J : Arr K) : Prop := ∀ p q k l : ℕ, p ≤ 2 → q ≤ 2 → k ≤ 4 → l ≤ 4 →
    E D J p q k l = 0


def Recovered (J : Arr K) : Prop := ∀ q k l : ℕ, q ≤ 5 → k ≤ 1 → l ≤ 4 →
    HH D r t (fun s v y => colStrip J 5 s v y * s^k * v^q * y^l) = 0

def FirstTests (J : Arr K) : Prop := ∀ p q k l : ℕ, k ≤ 4 → l ≤ 4 →
    (p ≤ 3 ∧ q ≤ 3 ∨ p = 4 ∧ q = 4 ∨ p ≤ 2 ∧ k ≤ 1 ∨ p = 3 ∧ q ≤ 5 ∧ k ≤ 1) →
    E D J p q k l = 0

def Divided (J B : Arr K) : Prop := ∀ u s v y, eval J u s v y = (s+y)*eval B u s v y

def NextCap (B : Arr K) : Prop :=
  ∀ i j k l, B i j k l ≠ 0 →
    i.val ≤ 5 ∧ j.val ≤ 5 ∧ k.val ≤ 4 ∧ l.val ≤ 4 ∧ i.val + j.val ≤ 8 ∧
    k.val + l.val ≤ 5 ∧ i.val + l.val ≤ 5 ∧ j.val + k.val ≤ 5

end
end Harborth.EvenStage.Ten
