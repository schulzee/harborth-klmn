import EvenScalarHigherPositive
import EvenStageChain
namespace Harborth.EvenStage.General
open Harborth.EvenScalar Harborth.EvenScalar.Grid Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d L : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : EvenScalar.Mask K (2*a) (2*d)) (J : Expansion4 K a d L)

/-- Coefficient of X^w in (1+X)^(-m) in characteristic two. -/
def series (K : Type) [Field K] (m w : ℕ) : K :=
  if m = 0 then (if w = 0 then 1 else 0) else (Nat.choose (m-1+w) w : K)

abbrev Index (J : Expansion4 K a d L) := Fin J.n × Fin (d+L)
namespace Expansion4
def weight (j : ℕ) (t : Index J) :=
  if j+t.2.val ≤ J.f t.1 then J.p t.1 * series K j t.2.val else 0
def left (j : ℕ) (t : Index J) := J.f t.1 - j - t.2.val
def right (t : Index J) := J.g t.1 + t.2.val
end Expansion4

def A (j : ℕ) (u s v y : K) :=
  ∑ t : Index J, u^(J.left j t) *
    EvenScalar.term (J.weight j t) (J.e t.1) (J.right t) (J.h t.1) s v y

def P (j p : ℕ) : EvenScalar.Tri K := fun s v y =>
  ∑ i, lagrangeWeight G.u i * G.u i^p * A J j (G.u i) s v y

def dual (m p q k l : ℕ) :=
  G.mom φ (P G J m p) q k l + G.mom φ (P G J m q) p k l

def W (j : ℕ) :=
  G.H φ (fun s v y => y * ∑ i, lagrangeWeight G.u i * (G.u i + v) *
    (A J j (G.u i) s v y)^2)

end
end Harborth.EvenStage.General
