import ThreeOdd47Cut

/-! Round 88 (square), §10, f=1. A degree e in [0,2d+1] has absolute
centered deviation beta + 1/2. Its list cost is triangular. -/
namespace Harborth.ThreeOdd47
open Finset Harborth.EvenStage.Positive.Filtration Harborth.MainConjecture
open Harborth.Even47 (F A BipTable)
noncomputable section

def beta (d e : ℕ) := (d-e)+(e-(d+1))
def marginal (d : ℕ) (m : ℕ → ℤ) (s : ℕ) :=
  ∑ e ∈ range (2*d+2), if s < beta d e then m e else 0
def variance (d : ℕ) (m : ℕ → ℤ) :=
  ∑ s ∈ range d, ((s:ℤ)+1) * marginal d m s

theorem triangle (b : ℕ) : 2 * (∑ i ∈ range b, ((i:ℤ)+1)) = (b:ℤ)*(b+1) := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ,mul_add,ih,Nat.cast_succ]; ring

theorem term (d e : ℕ) (he : e < 2*d+2) (m : ℤ) :
    8*(∑ s ∈ range d, ((s:ℤ)+1) * (if s < beta d e then m else 0)) =
      (((2:ℤ)*e-(↑(2*d+1:ℕ):ℤ))^2 - 1)*m := by
  have hb : beta d e ≤ d := by unfold beta; omega
  rw [← sum_subset (range_mono hb) (by
    intro s _ h; simp only [mem_range] at h; simp [h])]
  rw [sum_congr rfl (g := fun s : ℕ => ((s:ℤ)+1)*m) (fun s hs => by rw [if_pos (mem_range.mp hs)]),
    ← sum_mul]
  have t := triangle (beta d e)
  have z : (2*(beta d e : ℤ)+1)^2 = ((2:ℤ)*e-(↑(2*d+1:ℕ):ℤ))^2 := by
    rcases le_or_gt e d with h|h
    · rw [show 2*(beta d e : ℤ)+1 = -((2:ℤ)*e-(↑(2*d+1:ℕ):ℤ)) by unfold beta; omega, neg_sq]
    · rw [show 2*(beta d e : ℤ)+1 = (2:ℤ)*e-(↑(2*d+1:ℕ):ℤ) by unfold beta; omega]
  rw [← z]
  linear_combination 4*m*t

theorem eight (d : ℕ) (m : ℕ → ℤ) :
    8*variance d m = BipTable.eightVariance (2*d+1) m := by
  have p : Even47.Parity.eps (2*d+1) = 1 := by unfold Even47.Parity.eps; omega
  simp only [variance,marginal,mul_sum,BipTable.eightVariance,p]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  simpa only [mul_sum] using term d e (mem_range.mp he) (m e)

variable {a h d : ℕ} {Z : Type} [Field Z] [CharP Z 2] [Algebra F Z] [Infinite Z]
variable (B : B1 a h (2*d+1)) (v : O d)
variable (t : A (k a h) → Z) (u : O d → Z)
def degrees := w (D u ((cut B).cells.U t v))
def outer : ℤ := (cut B).count - (z (2*k a h) : ℤ)*z (2*d+1)
def surplus := outer B - variance d (degrees B v t u)

theorem surplus_nonneg (ha : 2 ≤ a)
    (ht : AlgebraicIndependent F t) (hu : Function.Injective u) :
    0 ≤ surplus B v t u := by
  have b := ((cut B).estimate t u (by unfold k; omega) ht hu v).2
  rw [Fintype.card_fin] at b
  change BipTable.eightVariance (2*d+1) (degrees B v t u) ≤ 8*outer B at b
  rw [← eight] at b
  unfold surplus
  omega

#print axioms eight
#print axioms surplus_nonneg
end
end Harborth.ThreeOdd47
