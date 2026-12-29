import ThreeOdd47Drawing
import ThreeOdd47Variance

/-! #257 (24) to #270 Input 1. Keep the terminal paired option separate,
since the single charge need not vanish at the last level. -/
namespace Harborth.ThreeOdd47
open Finset Harborth.EvenStage.Positive.Filtration Harborth.MainConjecture
open Harborth.Even47 (F A)
open scoped Classical
noncomputable section
variable {a h n d : ℕ} {Z : Type} [Field Z] [CharP Z 2] [Algebra F Z] [Infinite Z]

abbrev total (B : B1 a h n) : ℕ := fullCount B
def gap (B : B1 a h n) : ℤ := (total B:ℤ) - H (2*a+1) (2*h+1) n

variable (B : B1 a h (2*d+1)) (v : O d)
variable (t : A (k a h) → Z) (u : O d → Z)

/-- Only the single choices and the last paired choice of (24) are needed. -/
def Stage : Prop := ∃ C : ℕ → ℤ,
    excess B + outer B - b0 B v - ∑ s ∈ range d, C s ≤ gap B ∧
    (∀ s < d, ∀ j ≤ min a h, C s ≤ r B v j + (j:ℤ)*marginal d (degrees B v t u) s) ∧
    (∀ s < d, C s ≤ (↑(min a h)+1)*marginal d (degrees B v t u) s)

omit [CharP Z 2] in
theorem transfer (hs : Stage B v t u) :
    excess B - price B v + surplus B v t u ≤ gap B := by
  obtain ⟨C,lb,single,paired⟩ := hs
  let J := min a h
  let m := degrees B v t u
  have cmp : ∑ s ∈ range d, C s ≤
      (∑ s ∈ range J, (r B v (s+1):ℤ)) + variance d m := by
    have sub : (range d).filter (· < J) ⊆ range J :=
      fun s hs => mem_range.mpr (mem_filter.mp hs).2
    have le := sum_le_sum_of_subset_of_nonneg (f := fun s => (r B v (s+1):ℤ)) sub
      (fun i _ _ => Int.natCast_nonneg _)
    refine le_trans ?_ (add_le_add_left le (variance d m))
    unfold variance
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    by_cases hj : s < J
    · rw [if_pos hj]
      simpa only [Nat.cast_add,Nat.cast_one] using single s (mem_range.mp hs) (s+1) hj
    rw [if_neg hj,zero_add]
    have hn : 0 ≤ marginal d m s := by
      refine sum_nonneg fun e _ => ?_
      split
      · exact weight_nonneg u ((cut B).cells.U t v) e
      · exact le_rfl
    exact (paired s (mem_range.mp hs)).trans
      (mul_le_mul_of_nonneg_right (by unfold J at hj; omega) hn)
  unfold price surplus
  unfold J m at cmp
  omega

theorem table_bound (ha : 2 ≤ a) (hh : 2 ≤ h)
    (ht : AlgebraicIndependent F t) (hu : Function.Injective u)
    (hs : Stage B v t u) (p : SPo) :
    H (2*a+1) (2*h+1) (2*d+1) ≤ total B := by
  have l := transfer B v t u hs
  have m := p ha hh B v
  have z := surplus_nonneg B v t u ha ht hu
  unfold gap at l
  omega

#print axioms transfer
#print axioms table_bound
end
end Harborth.ThreeOdd47
