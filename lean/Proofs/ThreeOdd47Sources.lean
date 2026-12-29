import ThreeOdd47Total
import ThreeOdd47Steps
import TwoEven47Pool

/-! The source count of #257 §1 for e=f=1. The first width on side
B is d+1. Its extra contribution is exactly a² in the mixed target. -/
namespace Harborth.ThreeOdd47
open Module Harborth.EvenStage.Positive.Filtration
open Harborth.TwoEven47 (constant_dim mix)
noncomputable section
variable {a h d : ℕ} {Z : Type} [Field Z]
variable (φ : K a h →+* Z)

def rowsA (j : ℕ) := LinearMap.ker ((zeroA a h (a+1-j) (h-j)).map φ).mulVecLin
def rowsB (j : ℕ) := LinearMap.ker ((zeroB a h (a-j) (h+1-j)).map φ).mulVecLin

theorem rowsA_dim :
    (a+1)*h*(a+h+1) ≤ finrank Z (rowsA φ 0) + (2*a+1)*h := by
  let f := ((zeroA a h (a+1) h).map φ).mulVecLin
  have e := f.finrank_range_add_finrank_ker
  have u := (LinearMap.range f).finrank_le
  simp only [finrank_pi,Box,O,Fintype.card_prod,Fintype.card_fin] at e u
  change _ ≤ finrank Z (LinearMap.ker f) + _
  rw [mul_assoc,← e,add_comm]
  exact Nat.add_le_add_left u _

theorem rowsB_dim :
    a*(h+1)*(a+h+1) ≤ finrank Z (rowsB φ 0) + (2*h+1)*a := by
  let f := ((zeroB a h a (h+1)).map φ).mulVecLin
  have e := f.finrank_range_add_finrank_ker
  have u := (LinearMap.range f).finrank_le
  simp only [finrank_pi,Box,O,Fintype.card_prod,Fintype.card_fin] at e u
  change _ ≤ finrank Z (LinearMap.ker f) + _
  rw [mul_assoc,← e,add_comm]
  exact Nat.add_le_add_left u _

variable (u : O d → Z)
abbrev sourceA := space u (fun _ => rowsA φ 0) d
abbrev sourceB := space u (fun _ => rowsB φ 0) (d+1)

theorem sources (hu : Function.Injective u) :
    tau a h (2*d+1) + (a:ℤ)^2 ≤
      (finrank Z (sourceA φ u):ℤ) + finrank Z (sourceB φ u) := by
  rw [sourceA,sourceB,constant_dim hu (by omega),constant_dim hu (by omega)]
  have p := Nat.mul_le_mul_left d (rowsA_dim φ)
  have q := Nat.mul_le_mul_left (d+1) (rowsB_dim φ)
  zify at p q
  have half (x : ℕ) : (2*x+1)*(2*d+1)/2 = 2*x*d + x + d := by
    rw [show (2*x+1)*(2*d+1) = 2*(2*x*d+x+d)+1 by ring]
    omega
  rw [tau,half,half]
  push_cast
  linarith only [p,q]

theorem initial_of_mixed (hu : Function.Injective u)
    (B : B1 a h (2*d+1)) (p q : ℕ → ℕ → ℤ)
    (rank : (finrank Z (sourceA φ u):ℤ) + finrank Z (sourceB φ u) ≤
      mix B (ix a h) + (p 0 d + q 0 (d+1))) :
    excess B + outer B + (a:ℤ)^2 - (p 0 d + q 0 (d+1)) ≤ gap B := by
  rw [gap_exact]
  linarith only [sources φ u hu,rank]

#print axioms sources
#print axioms initial_of_mixed
end
end Harborth.ThreeOdd47
