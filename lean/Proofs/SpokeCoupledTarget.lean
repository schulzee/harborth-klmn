import SpokeBalanceFill
import SpokeBalanceMono
import SpokeCoupledDefs
import SpokeStrict

namespace Harborth.BasePaper.Spoke.Coupled
open Harborth.ParallelSmallOdd Finset Polynomial Pencil
noncomputable section
variable {K : Type} [Field K] {a d h : ℕ}

abbrev MatrixU (K : Type) (a d h : ℕ) := Index a d h → Index a d h → K

def highest (A : MatrixU K a d h) (L : ℕ) (r x y : K) :=
  ∑ p, ∑ q, if p.k+L=h then A p q * r^p.j * (gg q x y / (x+y)^(L+1)) else 0

theorem highest_zero_mul (A : MatrixU K a d h) (r x y : K) (ne : x+y ≠ 0) :
    highest A 0 r x y * (x+y) =
      ∑ p, ∑ q, if p.k=h then A p q * r^p.j * gg q x y else 0 := by
  simp only [highest,sum_mul,ite_mul,zero_mul,Nat.add_zero,zero_add,pow_one]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split <;> first | rfl | rw [mul_assoc,div_mul_cancel₀ _ ne]

variable (G : Grid K (2*a+1) (2*d)) (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
  (A : MatrixU K a d h) (L : ℕ)

def Incidence : Prop := ∀ i j,
    highest A L (G.s i) (G.t j) (G.s i) = 0 ∧
    highest A L (G.t j) (G.t j) (G.s i) = 0

def Terminal : Prop := ∀ (i₀ : Fin (2*a+1)) (j₀ : Fin (2*d)) (α bx by' : ℕ),
    α < a+d → bx < d+L → by' ≤ a+L →
    (∑ p, ∑ q, if p.k+L=h then A p q *
      ∑ i : Cell a d, ∑ j : Cell a d, fill i₀ j₀ (G.spoke α p.j) i *
        coupled G q bx by' L j.1 j.2 * D.matrix K (.inl i) (.inl j) else 0) = 0

def GridOnly : Prop := ∀ (b ax ay bx by' : ℕ), b ≤ L → ax < d → ay ≤ a →
    bx < d+b → by' ≤ a+b →
    (∑ p, ∑ q, if p.k+b ≤ h then A p q *
      ∑ i : Cell a d, ∑ j : Cell a d, (G.base i.1 i.2 *
        (G.t i.2 ^ (ax+min p.j d) * G.s i.1 ^ (ay+(p.j-d))) *
        (G.t i.2/(G.t i.2+G.s i.1))^(h-b-p.k)) *
        coupled G q bx by' b j.1 j.2 * D.matrix K (.inl i) (.inl j) else 0) = 0
end
end Harborth.BasePaper.Spoke.Coupled
