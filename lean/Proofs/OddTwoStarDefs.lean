import OddTwoDefs
import EvenStageDelete

/-! Scalar tests on rooted paths for the translated order-two system. -/
namespace Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

def col (J : Arr K a d) (i : Fin (d+2)) (s v y : K) :=
  ∑ j, ∑ k, ∑ l, J i j k l * s^k.val * v^j.val * y^l.val

def mid (J : Arr K a d) := col J ⟨d,by omega⟩
def top (J : Arr K a d) := col J (Fin.last (d+1))

def row (J : Arr K a d) (u v y : K) :=
  ∑ i, ∑ j, ∑ l, J i j (Fin.last (a+1)) l * u^i.val * v^j.val * y^l.val

def F (J : Arr K a d) (v y : K) :=
  ∑ j, ∑ l, J ⟨d,by omega⟩ j ⟨a-1,by omega⟩ l * v^j.val * y^l.val

variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d))

def Hsum (A : K → K → K → K) :=
  ∑ p, ∑ q, ∑ j, lagrangeWeight D.x p * lagrangeWeight D.x q * lagrangeWeight D.u j *
    D.matrix p c q j * A (D.x p) (D.u j) (D.x q)

def Vsum (A : K → K → K → K) :=
  ∑ i, ∑ j, ∑ q, lagrangeWeight D.u i * lagrangeWeight D.u j * lagrangeWeight D.x q *
    (D.matrix r i q j - D.matrix r c q j) * A (D.u i) (D.u j) (D.x q)

def U (P : K → K → K → K) (k t l : ℕ) :=
  Hsum D c (fun s v y => (s+y)*s^k*v^t*y^l*P s v y)

def V (P : K → K → K → K) (k t l : ℕ) :=
  Vsum D r c (fun u v y => (u+v)*u^k*v^t*y^l*P u v y)

def scalar (J : Arr K a d) :=
  Hsum D c (fun s v y => (s+y)*y*s^(a-2)*mid J s v y*F J v y)

def vertical (J : Arr K a d) :=
  Vsum D r c (fun u v y => (u+v)*u^(d-2)*y*F J v y*row J u v y)

end
end Harborth.EvenStage.OddTwo.Star
